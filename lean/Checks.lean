import Simplex
import Pairs
namespace PIR

theorem fewer {t s : Nat} {c} (h : Code t c) (le : s ≤ t) : Code s c := by
  refine ⟨h.1,fun v hv => ?_⟩
  obtain ⟨r,u,e,d,p⟩ := h.2 v hv
  refine ⟨r.take s,(r.drop s).flatten ++ u,by simp [e,Nat.min_eq_left le],?_,?_⟩
  · exact fun _ g => d _ (List.mem_of_mem_take g)
  rw [← List.append_assoc,← List.flatten_append,List.take_append_drop]
  exact p

theorem jointExists (q : Nat) : Code (8192*q+1929) (layers (q+1)) :=
  fewer (simplex (q+1) (by omega)).1 (by omega)

theorem at1148 (c : List V) (h : Code 9406345 c) : 18812690 ≤ c.length :=
  joint (q:=1148) (by decide) h
end PIR

-- Reports for the named results.
#print axioms PIR.fewer
#print axioms PIR.jointExists
#print axioms PIR.at1148
