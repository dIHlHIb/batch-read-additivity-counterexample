import Counting
namespace PIR

def parity (x : V) (n : Nat) : Bool :=
  match n with
  | 0 => false
  | k+1 => parity x k ^^ x.getLsbD k

def dot (f x : V) := parity (f &&& x) 14
def bit (f x : V) := (dot f x).toNat

theorem dc (f x : V) : dot f x = dot x f := by unfold dot; rw [BitVec.and_comm]
theorem dlAux (f x y : V) (n : Nat) : parity (f &&& (x ^^^ y)) n = (parity (f &&& x) n ^^ parity (f &&& y) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, ih, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    generalize parity (f &&& x) n = a
    generalize parity (f &&& y) n = b
    cases a <;> cases b <;> cases f.getLsbD n <;> cases x.getLsbD n <;> cases y.getLsbD n <;> rfl
theorem dl (f x y : V) : dot f (x ^^^ y) = (dot f x ^^ dot f y) := dlAux f x y 14


theorem dz (f : V) : dot f 0 = false := by
  have h := dl f 0 0
  simpa using h

def Rank (c : List V) := ∀ f ∈ U, ∃ x ∈ c, dot f x = true

def xorSum : List V → V
  | [] => 0
  | x::xs => x ^^^ xorSum xs

-- A binary span witness can drop all positions with coefficient zero.
def Reads (v : V) (t : Nat) (c : List V) :=
  ∃ (r : List (List V)) (unused : List V),
    r.length = t ∧ (∀ g ∈ r, xorSum g = v) ∧ (r.flatten ++ unused).Perm c

def Code (t : Nat) (c : List V) := Rank c ∧ ∀ v ∈ c, Reads v t c

theorem used (f : V) (g : List V) (h : dot f (xorSum g) = true) :
    1 ≤ total g (bit f) := by
  induction g with
  | nil => rw [xorSum, dz] at h; contradiction
  | cons a g ih =>
    rw [xorSum, dl] at h
    rw [tc]
    cases e : dot f a
    · simp [e] at h; have := ih h; omega
    simp [bit, e]

theorem weight {t : Nat} {c : List V} (h : Code t c) (f : V) (hf : f ∈ U) :
    t ≤ total c (bit f) := by
  obtain ⟨x,hx,ex⟩ := h.1 f hf
  obtain ⟨r,u,rfl,hr,hp⟩ := h.2 x hx
  rw [← perm hp, sumappend]
  apply Nat.le_add_right_of_le
  clear hp h
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatten_cons, sumappend, List.length_cons]
    have H := used f a (by rw [hr a (by simp), ex])
    have := ih (fun g hg => hr g (by simp [hg]))
    omega

theorem single (x : V) (i : Nat) (hi : i < 14) (n : Nat) :
    parity (BitVec.twoPow 14 i &&& x) n = (decide (i < n) && x.getLsbD i) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity, ih, BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
    by_cases h : i = n
    · subst i; simp [hi]
    have : i < n+1 ↔ i < n := by omega
    simp [h,this]

theorem detect (x : V) (hx : x ≠ 0) : ∃ f, dot f x = true := by
  apply Classical.byContradiction
  intro h
  apply hx
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have a := single x i hi 14
  have ne : dot (BitVec.twoPow 14 i) x ≠ true := fun e => h ⟨_,e⟩
  simp [dot, a, hi] at ne
  simp; exact ne

theorem half (x : V) (hx : x ≠ 0) : total Vs (fun f => bit f x) = 8192 := by
  obtain ⟨g,hg⟩ := detect x hx
  have h : total Vs (fun f => bit f x + bit (g ^^^ f) x) = total Vs (fun _ => 1) := by
    apply eqsum
    intro f _
    unfold bit
    rw [dc (g ^^^ f), dl, dc x g, hg, dc x f]
    cases dot f x <;> rfl
  rw [plus, shiftSum g (fun a => bit a x), const] at h
  have l : Vs.length = 16384 := by rw [Vs, List.length_cons, ulen]
  rw [l] at h
  omega

theorem quota {t : Nat} {c : List V} (h : Code t c) :
    16383*t ≤ 8192*c.length := by
  have a := mono (l:=U) (f:=fun _ => t) (g:=fun f => total c (bit f)) (weight h)
  rw [const, ulen, exchange] at a
  refine Nat.le_trans a ?_
  rw [Nat.mul_comm, ← const]
  apply mono
  intro x _
  by_cases e : x = 0
  · subst x; simp only [bit, dz, Bool.toNat_false, const, Nat.mul_zero]; omega
  have := half x e
  rw [Vs, tc] at this
  omega

theorem force {c : List V} {t} (h : Code t c) (hs : c.length < 2*t) (v : V)
    (hv : v ∈ U) : v ∈ c := by
  apply Classical.byContradiction
  intro miss
  have a : total Vs (fun f => t * bit f v) ≤
      total Vs (fun f => total c (fun x => bit f x * bit f v)) := by
    apply mono
    intro f _
    have E : total c (fun x => bit f x * bit f v) = bit f v * total c (bit f) := by
      rw [← scale]; exact eqsum (fun x _ => Nat.mul_comm _ _)
    rw [E, Nat.mul_comm t]
    by_cases e : f = 0
    · subst f; unfold bit; rw [dc 0 v, dz]; simp
    exact Nat.mul_le_mul_left _ (weight h f ((umem f).mpr e))
  have nv := (umem v).mp hv
  rw [scale, half v nv, exchange] at a
  have b : total c (fun x => total Vs (fun f => bit f x * bit f v)) ≤ total c (fun _ => 4096) := by
    apply mono
    intro x hx
    by_cases e : x = 0
    · subst x; simp only [bit, dz, Bool.toNat_false, Nat.zero_mul, const, Nat.mul_zero]; omega
    have ne : x ^^^ v ≠ 0 := by
      intro eq
      have E := congrArg (fun a => x ^^^ a) eq
      simp [← BitVec.xor_assoc] at E
      exact miss (E.symm ▸ hx)
    have z : total Vs (fun f => 2*(bit f x * bit f v) + bit f (x ^^^ v)) =
        total Vs (fun f => bit f x + bit f v) := by
      apply eqsum
      intro f _
      unfold bit
      rw [dl]
      cases dot f x <;> cases dot f v <;> rfl
    rw [plus, scale, plus, half x e, half v nv, half _ ne] at z
    omega
  rw [const] at b
  omega
end PIR

-- Reports for the named results.
#print axioms PIR.dc
#print axioms PIR.dlAux
#print axioms PIR.dl
#print axioms PIR.dz
#print axioms PIR.used
#print axioms PIR.weight
#print axioms PIR.single
#print axioms PIR.detect
#print axioms PIR.half
#print axioms PIR.quota
#print axioms PIR.force
