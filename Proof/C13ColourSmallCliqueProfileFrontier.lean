module
import all C13SmallCliqueProfileNumbers

/-! Christian Hissibini, private. Apply the checked numerical ledger
to the exact cut of the recruited block in the original colouring. -/
namespace Erdos556External.C13ColourSmallCliqueProfileFrontier

open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueCoreDebits (Debits)
open C13SmallCliqueBudget (score scoreWith)
open C13SmallCliquePhysicalCut (marked light exterior)
open C13SmallCliqueProfileNumbers (ceiling)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourPentagonFrontier (Terminal)
open C12ShortCircumference (relation)
set_option autoImplicit false

structure Survives {n : Nat} {G : RamseyC12.Graph n} (T : Triangular G) where
  debits : Debits T
  length : T.route.length ≤ ceiling T.a n
  short : T.route.length ≤ 20
  index : Fin 12
  actual : index.val+11=T.route.length
  budget : C13OddRimBudget.manuscriptFloor n≤
    score T.a index (marked T).card (light T).card debits.cut.parts debits.cut.core.right.card
  actualBudget : C13OddRimBudget.manuscriptFloor n≤
    scoreWith T.a index (marked T).card (light T).card debits.cut.parts debits.cut.core.right.card
      (G.edgeCountIn (exterior T).toList)

private theorem make {n : Nat} {G : RamseyC12.Graph n} {T : Triangular G} (D : Debits T)
    (brief : T.route.length ≤ 22) (lo : 38 ≤ n) (hi : n ≤ 49)
    (floor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) :
    Nonempty (Survives T) := by
  let q : Fin 12 := ⟨T.route.length-11,by have := T.long;omega⟩
  have eq : q.val+11=T.route.length := by have := T.long;change T.route.length-11+11=T.route.length;omega
  obtain ⟨size,marked,_,light,_,maxEdges,actual⟩ := C13SmallCliqueBudget.paid T D q eq hi avoid
  have valid := floor.trans maxEdges
  have length := C13SmallCliqueProfileNumbers.bound T.a q n _ _ _ _ lo hi (by simpa only [eq] using size) marked light valid
  rw [eq] at length
  have numbers : ∀ a : Fin 3,∀ m : Fin 12,ceiling a (38+m.val)≤20 := by decide +kernel
  have top := numbers T.a ⟨n-38,by omega⟩
  change ceiling T.a (38+(n-38))≤20 at top
  rw [show 38+(n-38)=n by omega] at top
  exact ⟨⟨D,length,length.trans top,q,eq,valid,floor.trans actual⟩⟩

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 39≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSix,shape⟩ :=
    C13ColourSmallCliqueCoreFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,stable,noSix,?_⟩
  · by_contra! short
    have eq : B.order=38 := by omega
    rcases shape with ⟨T,brief,⟨D⟩⟩|⟨order,_⟩
    · obtain ⟨bound⟩ := make D brief lower (by omega) floor noCycle
      have limit := bound.length
      have move : ceiling T.a B.order=ceiling T.a 38 := congrArg (ceiling T.a) eq
      have all : ∀ a : Fin 3,ceiling a 38=10 := by decide +kernel
      rw [move,all] at limit
      have := T.long
      omega
    omega
  rcases shape with ⟨T,brief,debits⟩|pentagons
  · obtain ⟨W⟩ := debits
    have upper : B.order≤49 := by
      have fit := Fintype.card_le_of_injective B.vertex B.injective
      simpa using fit
    exact Or.inl ⟨T,make W brief lower upper floor noCycle⟩
  exact Or.inr pentagons

#print axioms reduce
end Erdos556External.C13ColourSmallCliqueProfileFrontier
