module
import all Even50FourFanCases
import all Even50FourRecruit

namespace Erdos556External.Even50FourDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ) (stock : 40≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  have onlyEnds (i j : Fin 5) (gap : i.val+1<j.val) (b c : Exterior P Q apart)
      (shared : Even50FourRecruit.Shared i j b c) :=
    Even50FourFanCases.residual G minimum margin stock P Q apart standard detour b c
      shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2
  obtain ⟨i,j,gap,b,c,known⟩ := Even50FourRecruit.recruit G minimum margin stock P Q apart standard detour
  obtain ⟨rfl,rfl,bCap,_,qCap⟩ := onlyEnds i j gap b c known
  exact Even50FourRecruit.remove_last_case G minimum margin P Q apart standard detour b known.2.1 known.2.2.1
    bCap qCap (fun z w claim=>(by decide : (1 : Fin 5)≠0) (onlyEnds 1 3 (by decide) z w claim).1)

#print axioms extend
end Erdos556External.Even50FourDetour
