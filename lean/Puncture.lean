import Forms
namespace PIR

def Partition (c : List V) (v : V) :=
  ∃ r : List (List V), r.length = 1930 ∧ (∀ g ∈ r, xorSum g = v) ∧ r.flatten.Perm c

theorem puncture {c : List V} {v : V} (h : Partition (63::c) v) : Reads v 1929 c := by
  obtain ⟨r,len,hr,p⟩ := h
  obtain ⟨g,hg,hx⟩ := List.mem_flatten.mp (p.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨s,eq⟩ : ∃ s, r.Perm (g::s) := ⟨_, List.perm_cons_erase hg⟩
  obtain ⟨w,eg⟩ : ∃ w, g.Perm (63::w) := ⟨_, List.perm_cons_erase hx⟩
  have f := eq.flatten.symm.trans p
  rw [List.flatten_cons] at f
  have b := (eg.symm.append_right s.flatten).trans f
  rw [List.cons_append] at b
  have l := eq.length_eq
  rw [List.length_cons] at l
  exact ⟨s, w, by omega,
    fun x h' => hr x (eq.mem_iff.mpr (List.mem_cons_of_mem _ h')), List.perm_append_comm.trans b.cons_inv⟩

-- Exchange coordinate i with the omitted parity bit.
def swap (i : Nat) (x : V) : V :=
  let b := BitVec.twoPow 14 i
  x ^^^ (if dot (16383 ^^^ b) x then b else 0)

theorem xlc (a b c : V) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem linear (i : Nat) (x y : V) : swap i (x ^^^ y) = swap i x ^^^ swap i y := by
  simp only [swap,dl]
  cases dot (16383 ^^^ BitVec.twoPow 14 i) x <;>
    cases dot (16383 ^^^ BitVec.twoPow 14 i) y <;>
    simp [BitVec.xor_assoc, xlc, BitVec.xor_comm]

theorem mapSum (i : Nat) (g : List V) : xorSum (g.map (swap i)) = swap i (xorSum g) := by
  induction g with
  | nil => rw [List.map_nil,xorSum,swap,dz]; simp
  | cons x g ih => rw [List.map_cons,xorSum,xorSum,linear,ih]

theorem transport {c v i} (h : Partition c v) (p : (List.map (swap i) c).Perm c) :
    Partition c (swap i v) := by
  obtain ⟨r,l,hr,hp⟩ := h
  refine ⟨r.map (List.map (swap i)), by rw [List.length_map,l], ?_, ?_⟩
  · intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    rw [mapSum, hr g hg]
  rw [← List.map_flatten]
  exact (hp.map _).trans p

def nextIndex (x : V) := ((List.range 14).find? fun j =>
      if parity x 14 then decide (j < 6) && !(x.getLsbD j)
      else decide (6 ≤ j) && x.getLsbD j).getD 14

def reach (x : V) : Nat → V
  | 0 => 63
  | n+1 =>
    let i := nextIndex x
    if i < 14 then swap i (reach (swap i x) n) else 63

theorem reached {c} (base : Partition c 63) (p : ∀ i < 14, (c.map (swap i)).Perm c)
    (n : Nat) (x : V) : Partition c (reach x n) := by
  induction n generalizing x with
  | zero => exact base
  | succ n ih =>
    rw [reach]
    split
    · exact transport (ih _) (p _ (by assumption))
    exact base

def sorted (c : List V) := c.mergeSort (fun x y => decide (x.toNat ≤ y.toNat))
theorem permSorted {c d} (h : sorted c = sorted d) : c.Perm d :=
  (List.mergeSort_perm c _).symm.trans (h.symm ▸ (show (sorted d).Perm d from List.mergeSort_perm d _))

theorem fromTable (c : List V) (r : List (List V))
    (t : c.length = 5004 ∧ U.all (fun f => c.any (dot f)) = true ∧
      r.length = 1930 ∧ r.all (fun g => xorSum g == 63) = true ∧
      sorted r.flatten = sorted (63::c) ∧
      (List.range 14).all (fun i => sorted ((63::c).map (swap i)) == sorted (63::c)) = true ∧
      c.all (fun x => reach x 12 == x) = true) : c.length = 5004 ∧ Code 1929 c := by
  obtain ⟨len,rank,n,sums,sorts,swaps,paths⟩ := t
  have b : Partition (63::c) 63 := ⟨r,n,fun g hg =>
    eq_of_beq (List.all_eq_true.mp sums g hg),permSorted sorts⟩
  refine ⟨len,fun f hf => List.any_eq_true.mp (List.all_eq_true.mp rank f hf),?_⟩
  intro x hx
  have h := reached b (fun i hi => permSorted (eq_of_beq
    (List.all_eq_true.mp swaps i (List.mem_range.mpr hi)))) 12 x
  rw [eq_of_beq (List.all_eq_true.mp paths x hx)] at h
  exact puncture h
end PIR

-- Reports for the named results.
#print axioms PIR.puncture
#print axioms PIR.xlc
#print axioms PIR.linear
#print axioms PIR.mapSum
#print axioms PIR.transport
#print axioms PIR.reached
#print axioms PIR.permSorted
#print axioms PIR.fromTable
