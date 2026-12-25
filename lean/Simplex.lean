import Forms
namespace PIR
theorem collect (l : List V) (f : V → V) :
    (l.map fun x => [x,f x]).flatten.Perm (l ++ l.map f) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append]
    exact .cons _ ((List.Perm.cons _ ih).trans (List.perm_middle.symm))

theorem flats (r : List (List V)) (p : V → Bool) :
    (r.map (List.filter p)).flatten = r.flatten.filter p := by
  exact List.filter_flatten.symm

theorem nozero (g : List V) : xorSum (g.filter (· != 0)) = xorSum g := by
  induction g with
  | nil => rfl
  | cons x l ih =>
    by_cases e : x = 0
    · subst x; rw [List.filter_cons_of_neg (by decide), ih, xorSum]; exact BitVec.zero_xor.symm
    rw [List.filter_cons_of_pos (p:=fun y : V => y != 0) (bne_iff_ne.mpr e), xorSum, ih, xorSum]

theorem layer (v : V) (hv : v ∈ U) : Reads v 8192 U := by
  let f := fun x => v ^^^ x
  let p := fun x => decide (x.toNat < (f x).toNat)
  let l := Vs.filter p
  have ff (x : V) : f (f x) = x := by simp [f,← BitVec.xor_assoc]
  have ne (x : V) : f x ≠ x := by
    intro e
    have a := congrArg (fun y => y ^^^ x) e
    have : v = 0 := by simpa [f,BitVec.xor_assoc] using a
    exact (umem v).mp hv this
  have flip (x : V) : (!p (f x)) = p x := by
    have e : (f x).toNat ≠ x.toNat := fun h => ne x (BitVec.eq_of_toNat_eq h)
    rw [Bool.eq_iff_iff]; simp [p,ff]; omega
  have other : (l.map f).Perm (Vs.filter (fun x => !p x)) := by
    have h := List.Perm.filter (fun x => !p x) (shift v)
    have e : ∀ a : List V, (a.map f).filter (fun x => !p x) = (a.filter p).map f := by
      intro a
      induction a with
      | nil => rfl
      | cons x a ih =>
        simp only [List.filter_cons,List.map_cons,flip,ih]; split <;> rfl
    change ((Vs.map f).filter _).Perm _ at h
    rw [e] at h; exact h
  have joined : (l ++ l.map f).Perm Vs :=
    ((List.Perm.refl l).append other).trans (List.filter_append_perm _ _)
  have size := joined.length_eq
  rw [List.length_append,List.length_map, Vs, List.length_cons, ulen] at size
  let r := l.map (fun x => [x,f x])
  refine ⟨r.map (List.filter (· != 0)), [], ?_, ?_, ?_⟩
  · simp only [r,List.length_map]; omega
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    rw [nozero]
    simp [xorSum,f,BitVec.xor_comm v x,← BitVec.xor_assoc]
  rw [List.append_nil, flats]
  have h := List.Perm.filter (· != 0) ((collect l f).trans joined)
  have e : U.filter (· != 0) = U := List.filter_eq_self.mpr fun x hx => by
    exact bne_iff_ne.mpr ((umem x).mp hx)
  rw [Vs, List.filter_cons, if_neg (by decide), e] at h
  exact h

theorem together {a b c d v} (h : Reads v a c) (g : Reads v b d) :
    Reads v (a+b) (c++d) := by
  obtain ⟨r,u,rfl,hr,hp⟩ := h
  obtain ⟨s,w,rfl,hs,hq⟩ := g
  refine ⟨r++s,u++w,List.length_append,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hr x h
    exact hs x h
  rw [List.flatten_append]
  apply List.Perm.trans _ (hp.append hq)
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

def layers : Nat → List V
  | 0 => []
  | q+1 => U ++ layers q

theorem copies (q : Nat) : (layers q).length = 16383*q ∧
    (∀ v ∈ layers q, v ∈ U) ∧ ∀ v ∈ U, Reads v (8192*q) (layers q) := by
  induction q with
  | zero =>
    refine ⟨rfl,by simp [layers],fun v _ => ⟨[],[],rfl,by simp,.nil⟩⟩
  | succ q ih =>
    rw [layers, List.length_append, ulen, ih.1]
    refine ⟨by omega, fun v hv => ?_, fun v hv => ?_⟩
    · exact (List.mem_append.mp hv).elim id (ih.2.1 v)
    rw [Nat.mul_succ, Nat.add_comm]
    exact together (layer v hv) (ih.2.2 v hv)

theorem simplex (q : Nat) (hq : 0 < q) : Code (8192*q) (layers q) ∧
    (layers q).length = 16383*q ∧ ∀ c, Code (8192*q) c → 16383*q ≤ c.length := by
  obtain ⟨hl,hm,hr⟩ := copies q
  refine ⟨⟨?_,fun v hv => hr v (hm v hv)⟩,hl,fun c hc => ?_⟩
  · intro f hf
    obtain ⟨x,hx⟩ := detect f ((umem f).mp hf)
    rw [dc] at hx
    have ne : x ≠ 0 := by intro e; rw [e,dz] at hx; exact Bool.false_ne_true hx
    refine ⟨x,?_,hx⟩
    cases q with
    | zero => omega
    | succ => exact List.mem_append.mpr (.inl ((umem x).mpr ne))
  have := quota hc
  omega
#print axioms simplex
end PIR

-- Reports for the named results.
#print axioms PIR.collect
#print axioms PIR.flats
#print axioms PIR.nozero
#print axioms PIR.layer
#print axioms PIR.together
#print axioms PIR.copies
