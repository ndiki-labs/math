module
import all C13ColourOrder45CliqueFrontier
import all C13Order45FourteenWide

/-! Christian Hissibini, private. An order-45 block in the real
colouring has either a triangular return of length eleven to thirteen
or a four-clique with an eleven-edge return outside the 24-mark profile. -/
namespace Erdos556External.C13ColourOrder45ShortReturns

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueProfileNumbers (ceiling)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def Residual {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  (T.a=0 ∧ 11≤T.route.length ∧ T.route.length≤13) ∨
    (T.a=1 ∧ T.route.length=11 ∧ (marked T).card≠24)

theorem shape {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T) (order : n=45)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (earlier : C13ColourOrder45CliqueFrontier.Residual T) : Residual T := by
  subst n
  change 382≤G.edgeCount at dense
  have lo := T.long
  have hi := S.length
  obtain ⟨balance,_,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have sub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset sub
  have mc := Finset.card_le_card sub
  have exclude (kind : T.a=0 ∨ T.a=1) (length : T.route.length=14) : False := by
    apply C13Order45FourteenWide.excludes T kind length _ avoid dense
    unfold C13Order45FourteenWide.size
    omega
  rcases earlier with tri|⟨four,h|h⟩
  · have top : T.route.length≤14 := hi.trans_eq (by rw [tri];decide)
    refine .inl ⟨tri,lo,?_⟩
    by_contra! near
    exact exclude (.inl tri) (by omega)
  · exact .inr ⟨four,h⟩
  exact (exclude (.inr four) h).elim

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 45≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧ (B.order=45→Residual T)) ∨
        (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder45CliqueFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,earlier⟩|pentagons
  · exact .inl ⟨T,⟨S⟩,fun h=>shape S h floor noCycle (earlier h)⟩
  exact .inr pentagons

#print axioms reduce
end Erdos556External.C13ColourOrder45ShortReturns
