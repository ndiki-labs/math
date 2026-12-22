module
import all ShortExteriorSplice
import all C16FourTransportBook
import all C16RecruitBook
namespace Erdos556External.C16FourDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (one : 1≤surplus) (degreeFloor : 11≤δ) (stock : 15≤δ+surplus)
    (strong : 27≤2*δ+surplus) (linksFloor : 8≤links) (long : 10≤p) (roof : p≤13)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (15-p))
    (start finish : Fin (p+1)) (shape : start.val+7=finish.val ∨ (p=13 ∧ start.val+8=finish.val))
    (small : p=13 → start.val+7=finish.val → 16≤δ+surplus)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish)) :
    OutsideExtension P Q := by
  classical
  have standard : ¬Extends P := by
    rintro ⟨d,lo,hi,T,first,last⟩
    exact absent ⟨d,lo,by omega,T,first,last⟩
  by_contra detour
  obtain ⟨i,j,apartRows,b,c,shared⟩ := C16FourRecruit.recruit G minimum margin stock long roof P Q apart
    start finish shape degreeFloor linksFloor connected small enter leave standard detour
  exact C16FourCases.exclude G minimum margin one degreeFloor stock long roof P Q apart standard detour
    start finish (by omega) enter leave b c shared.1 i j apartRows shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.C16FourDetour
