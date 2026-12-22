module
import all Odd34FourTwin
import all Odd34FourFanCases
import all Odd34FourRecruit

namespace Erdos556External.Odd34FourDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ) (stock : 42≤δ) (long : 10≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  have onlyEnds (i j : Fin 5) (gap : i.val+1<j.val) (b c : Exterior P Q apart)
      (shared : Odd34FourRecruit.Shared i j b c) :=
    Odd34FourFanCases.residual G minimum margin stock P Q apart standard detour b c
      shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2
  obtain ⟨i,j,gap,b,c,known⟩ := Odd34FourRecruit.recruit G minimum margin stock P Q apart standard detour
  obtain ⟨rfl,rfl,bCap,cCap,lastCase⟩ := onlyEnds i j gap b c known
  rcases lastCase with qCap|⟨adjacent,complete⟩
  · exact Odd34FourRecruit.remove_last_case G minimum margin P Q apart standard detour b known.2.1 known.2.2.1
      bCap qCap (fun z w claim=>(by decide : (1 : Fin 5)≠0) (onlyEnds 1 3 (by decide) z w claim).1)
  exact Odd34FourTwin.exclude G minimum margin long P Q apart standard detour b c known.1
    known.2.1 known.2.2.1 known.2.2.2.1 known.2.2.2.2 bCap cCap adjacent complete

#print axioms extend
end Erdos556External.Odd34FourDetour
