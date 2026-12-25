import Forms
namespace PIR
theorem xr (x : V) : x ^^^ (0:V) = x := BitVec.xor_zero
theorem xl (x : V) : (0:V) ^^^ x = x := BitVec.zero_xor
def mult (c : List V) (x : V) := if x = 0 then 0 else c.count x
def supply (c : List V) (v : V) :=
  total Vs (fun x => min (mult c x) (mult c (x ^^^ v)))
def credit (c : List V) (v : V) := 2*c.length + 4*mult c v + supply c v

theorem mplus (a b : List V) (x : V) : mult (a++b) x = mult a x + mult b x := by
  unfold mult; split <;> simp

theorem more (a b : List V) (v : V) : credit a v + credit b v ≤ credit (a++b) v := by
  have h : supply a v + supply b v ≤ supply (a++b) v := by
    unfold supply
    rw [← plus]; apply mono
    intro x _; rw [mplus, mplus]; omega
  unfold credit; rw [List.length_append, mplus]; omega

theorem oneRead {v : V} (hv : v ≠ 0) (g : List V) (e : xorSum g = v) :
    6 ≤ credit g v := by
  by_cases hv' : v ∈ g
  · have := List.count_pos_iff.mpr hv'
    have hl : 1 ≤ g.length := by cases g <;> simp_all only [List.not_mem_nil, List.length_cons, Nat.succ_pos] <;> omega
    unfold credit mult; rw [if_neg hv]; omega
  match g with
  | [] => exact (hv e.symm).elim
  | [x] =>
    rw [xorSum, xorSum, xr] at e
    exact (hv' (by rw [← e]; simp)).elim
  | [x,y] =>
    rw [xorSum, xorSum, xorSum, xr] at e
    have nx : x ≠ 0 := by
      intro ex; rw [ex, xl] at e; exact hv' (by rw [← e]; simp)
    have ny : y ≠ 0 := by
      intro ey; rw [ey, xr] at e; exact hv' (by rw [← e]; simp)
    have px : 1 ≤ mult [x,y] x := by
      rw [mult, if_neg nx]; exact List.count_pos_iff.mpr (by simp)
    have py : 1 ≤ mult [x,y] y := by
      rw [mult, if_neg ny]; exact List.count_pos_iff.mpr (by simp)
    have xy : x ^^^ v = y := by rw [← e, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have yx : y ^^^ v = x := by rw [← e, BitVec.xor_comm x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have ne : x ≠ y := by intro E; rw [E, BitVec.xor_self] at e; exact hv e.symm
    have h : total Vs (fun z => (if z = x then 1 else 0) + (if z = y then 1 else 0)) ≤ supply [x,y] v := by
      apply mono; intro z _
      by_cases ex : z = x
      · subst z; rw [xy, if_pos rfl, if_neg ne]; omega
      by_cases ey : z = y
      · subst z; rw [yx, if_neg ex, if_pos rfl]; omega
      rw [if_neg ex, if_neg ey]; omega
    rw [plus, mass, mass, allcount, allcount] at h
    unfold credit; simp only [List.length_cons, List.length_nil]; omega
  | x::y::z::gs => unfold credit; simp only [List.length_cons]; omega

theorem demand {v : V} (hv : v ≠ 0) {t c} (h : Reads v t c) :
    6*t ≤ credit c v := by
  obtain ⟨r,u,rfl,hr,hp⟩ := h
  have cp : credit (r.flatten ++ u) v = credit c v := by
    unfold credit supply mult
    simp only [hp.length_eq, hp.count_eq]
  rw [← cp]
  clear cp hp
  induction r with
  | nil => simp
  | cons g r ih =>
    rw [List.flatten_cons, List.append_assoc, List.length_cons]
    have := ih (fun x hx => hr x (by simp [hx]))
    have := oneRead hv g (hr g (by simp))
    have := more g (r.flatten ++ u) v
    omega

theorem massBound (c : List V) : total U (mult c) ≤ c.length := by
  have h := expand c (fun _ => 1)
  simp only [Nat.mul_one, Vs, tc, const] at h
  have b : total U (mult c) = total U c.count := by
    apply eqsum; intro x hx; exact if_neg ((umem x).mp hx)
  omega

-- An integer supporting line for the sum of the minima in one row.
theorem row {c : List V} {q u : Nat} (hu : u ≤ 16383) (hc : c.length ≤ 16383*q+u) (a : Nat) :
    total Vs (fun y => min a (mult c y)) ≤ (16383-u)*q + u*a := by
  have eq : (16383-u)*q + u*q = 16383*q := by rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  rw [Vs, tc, show mult c 0 = 0 from if_pos rfl, Nat.min_zero, Nat.zero_add]
  by_cases ha : a ≤ q
  · have h := mono (l:=U) (f:=fun y => min a (mult c y)) (g:=fun _ => a) (fun _ _ => Nat.min_le_left _ _)
    rw [const, ulen] at h
    have := Nat.mul_le_mul_left (16383-u) ha
    have e : (16383-u)*a + u*a = 16383*a := by rw [← Nat.add_mul, Nat.sub_add_cancel hu]
    omega
  have h := mono (l:=U) (f:=fun y => min a (mult c y)) (g:=mult c) (fun _ _ => Nat.min_le_right _ _)
  have := massBound c
  have h' := Nat.mul_le_mul_left u (show q+1 ≤ a by omega)
  rw [Nat.mul_succ] at h'
  omega

theorem obstruction {c : List V} {t q u : Nat} (h : Code t c)
    (hu : u ≤ 16383) (hc : c.length ≤ 16383*q+u) (hs : c.length < 2*t) :
    16383*(6*t) ≤ 16383*(2*c.length) + 3*c.length +
      16383*((16383-u)*q) + u*c.length := by
  have lo := mono (l:=U) (f:=fun _ => 6*t) (g:=credit c)
    (fun v hv => demand ((umem v).mp hv) (h.2 v (force h hs v hv)))
  unfold credit at lo
  rw [const, plus, plus, const, ulen, scale] at lo
  have hi : total Vs (supply c) ≤ total U (fun x => (16383-u)*q + u*mult c x) := by
    unfold supply
    rw [exchange, Vs, tc]
    have z : total (0::U) (fun v => min (mult c 0) (mult c (0 ^^^ v))) = 0 := by
      simp only [show mult c 0 = 0 from if_pos rfl, Nat.zero_min, const, Nat.mul_zero]
    rw [z, Nat.zero_add]
    apply mono
    intro x _
    exact Nat.le_trans (Nat.le_of_eq (shiftSum x (fun y => min (mult c x) (mult c y)))) (row hu hc (mult c x))
  have diag : supply c 0 = total U (mult c) := by
    unfold supply
    simp only [xr, Nat.min_self]
    rw [Vs, tc, show mult c 0 = 0 from if_pos rfl, Nat.zero_add]
  rw [Vs, tc, diag, plus, const, ulen, scale] at hi
  have b := massBound c
  have := Nat.mul_le_mul_left u b
  omega

theorem joint {c : List V} {q : Nat} (hq : q ≥ 1148) (h : Code (8192*q+1929) c) :
    16383*q+5006 ≤ c.length := by
  apply Nat.le_of_not_gt; intro hc
  have := obstruction (q:=q) (u:=5005) h (by decide) (by omega) (by omega)
  omega

theorem stronger {c : List V} {q : Nat} (hq : q ≥ 1161) (h : Code (8192*q+1929) c) :
    16383*q+5019 ≤ c.length := by
  apply Nat.le_of_not_gt; intro hc
  have := obstruction (q:=q) (u:=5018) h (by decide) (by omega) (by omega)
  omega
#print axioms quota
#print axioms force
#print axioms obstruction
#print axioms joint
#print axioms stronger
end PIR

-- Reports for the named results.
#print axioms PIR.xr
#print axioms PIR.xl
#print axioms PIR.mplus
#print axioms PIR.more
#print axioms PIR.oneRead
#print axioms PIR.demand
#print axioms PIR.massBound
#print axioms PIR.row
