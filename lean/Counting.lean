import Std

namespace PIR
abbrev V := BitVec 14

def total (l : List α) (f : α → Nat) := (l.map f).sum
variable {α β : Type}

@[simp] theorem tn (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem tc (x : α) (l : List α) (f : α → Nat) :
    total (x::l) f = f x + total l f := by simp [total]

theorem plus (l : List α) (f g : α → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l <;> simp only [tn, tc, *] <;> omega

theorem scale (l : List α) (c : Nat) (f : α → Nat) :
    total l (fun x => c * f x) = c * total l f := by
  induction l <;> simp [Nat.mul_add, *]

theorem const (l : List α) (c : Nat) :
    total l (fun _ => c) = l.length * c := by
  induction l <;> simp [Nat.succ_mul, Nat.add_comm, *]

theorem mono {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [tc]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem eqsum {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g :=
  Nat.le_antisymm (mono fun x hx => Nat.le_of_eq (h x hx)) (mono fun x hx => Nat.le_of_eq (h x hx).symm)

theorem exchange (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l <;> simp [const, plus, *]

theorem perm {l r : List α} (h : l.Perm r) (f : α → Nat) : total l f = total r f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [tc]; omega
  | trans _ _ h g => exact h.trans g

theorem mass (l : List α) [DecidableEq α] (x : α) :
    total l (fun y => if y = x then 1 else 0) = l.count x := by
  induction l <;> simp [List.count_cons, *, Nat.add_comm]

theorem mapped (l : List α) (f : α → β) (g : β → Nat) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total, Function.comp_def]

theorem sumappend (l r : List α) (f : α → Nat) :
    total (l ++ r) f = total l f + total r f := by
  induction l <;> simp [*, Nat.add_assoc]

theorem rangeOne (n i : Nat) (hi : i < n) : (List.range n).count i = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.count_append]
    by_cases e : n = i
    · subst i
      rw [List.count_eq_zero.mpr (by simp)]
      simp
    simp [List.count_cons, e, ih (by omega)]

def U : List V := (List.range 16383).map (fun i => BitVec.ofNat 14 (i+1))
theorem ulen : U.length = 16383 := by simp [U]
theorem unat (x : V) : x.toNat < 16384 := x.isLt
theorem ucount (x : V) : U.count x = if x = 0 then 0 else 1 := by
  rw [← mass, U, mapped]
  have b := unat x
  have z : x.toNat = 0 ↔ x = 0 := (BitVec.toNat_eq (x:=x) (y:=(0:V))).symm
  by_cases e : x = 0
  · rw [if_pos e]
    have H : ∀ i ∈ List.range 16383, BitVec.ofNat 14 (i+1) ≠ x := by
      intro i hi E
      have := congrArg BitVec.toNat E
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i+1 < 16384 by
        have := List.mem_range.mp hi; omega)] at this
      have := z.mpr e; omega
    exact (eqsum (g := fun _ => 0) (fun i hi => if_neg (H i hi))).trans (by rw [const, Nat.mul_zero])
  rw [if_neg e]
  refine Eq.trans ?_ ((mass _ _).trans (rangeOne 16383 (x.toNat-1) (by omega)))
  apply eqsum
  intro i hi
  have := List.mem_range.mp hi
  have E : BitVec.ofNat 14 (i+1) = x ↔ i = x.toNat - 1 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i+1 < 16384 by omega)]
    have h0 : x.toNat ≠ 0 := fun h => e (z.mp h)
    omega
  simp only [E]

theorem umem (x : V) : x ∈ U ↔ x ≠ 0 := by
  rw [← List.count_pos_iff, ucount]; split <;> simp_all

def Vs := (0:V)::U
theorem allcount (x : V) : Vs.count x = 1 := by
  rw [Vs, List.count_cons, ucount]
  by_cases e : x = 0
  · rw [if_pos e, if_pos (by rw [e]; rfl)]
  rw [if_neg e, if_neg (fun h => e (eq_of_beq h).symm)]

theorem shift (x : V) : (Vs.map (fun y => x ^^^ y)).Perm Vs := by
  apply List.perm_iff_count.mpr
  intro y
  rw [allcount, ← allcount (x ^^^ y), ← mass, ← mass, mapped]
  apply eqsum
  intro a _
  have e : x ^^^ a = y ↔ a = x ^^^ y := by
    constructor
    · intro h; rw [← h]; simp [← BitVec.xor_assoc]
    · intro h; rw [h]; simp [← BitVec.xor_assoc]
  simp only [e]

theorem shiftSum (x : V) (f : V → Nat) :
    total Vs (fun y => f (x ^^^ y)) = total Vs f := by
  simpa only [mapped] using perm (shift x) f

theorem expand (c : List V) (f : V → Nat) :
    total Vs (fun x => c.count x * f x) = total c f := by
  induction c with
  | nil => simp [const]
  | cons a c ih =>
    have h : ∀ x : V, (a::c).count x * f x =
        c.count x * f x + f a * (if x = a then 1 else 0) := by
      intro x
      by_cases e : x = a <;> simp [List.count_cons, e, Ne.symm, Nat.add_mul, eq_comm]
    rw [eqsum (fun x _ => h x), plus, ih, scale, mass, allcount, tc, Nat.mul_one, Nat.add_comm]

end PIR

-- Reports for the named results.
#print axioms PIR.tn
#print axioms PIR.tc
#print axioms PIR.plus
#print axioms PIR.scale
#print axioms PIR.const
#print axioms PIR.mono
#print axioms PIR.eqsum
#print axioms PIR.exchange
#print axioms PIR.perm
#print axioms PIR.mass
#print axioms PIR.mapped
#print axioms PIR.sumappend
#print axioms PIR.rangeOne
#print axioms PIR.ulen
#print axioms PIR.unat
#print axioms PIR.ucount
#print axioms PIR.umem
#print axioms PIR.allcount
#print axioms PIR.shift
#print axioms PIR.shiftSum
#print axioms PIR.expand
