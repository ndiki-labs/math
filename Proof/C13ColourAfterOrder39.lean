module
import all C13SmallCliqueDenseExterior

/-! Christian Hissibini, private. The remaining order-39 profiles
force a nearly complete exterior and many marked vertices. They are
incompatible with the ten-edge routes in that exterior. -/
namespace Erdos556External.C13ColourAfterOrder39

open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliqueBudget (score scoreWith)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueDenseExterior (cutoff)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourPentagonFrontier (Terminal)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem numbers : ∀ a : Fin 3,∀ q : Fin 12,∀ h : Fin 35,
    let w := 39-clique a-(q.val+11)-1
    let l := w-h.val
    h.val ≤ w → C13OddRimBudget.manuscriptFloor 39 ≤ score a q h.val l 0 0 →
    (w=22 ∨ w=23) ∧ 18 ≤ h.val ∧
    scoreWith a q h.val l 0 0 (cutoff w-1) < C13OddRimBudget.manuscriptFloor 39 := by decide +kernel

private theorem cannot {n : Nat} {G : RamseyC12.Graph n} {T : Triangular G} (at39 : n=39) (S : Survives T)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ k : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (k i) (k j)=true) : False := by
  subst n
  let h := (marked T).card
  let l := (light T).card
  let q := S.index
  let D := S.debits
  let c := D.cut.parts
  let v := D.cut.core.right.card
  have hFit : degree T.a*c ≤ h := by
    change degree T.a*c ≤ h
    have fit := Finset.card_le_card D.cut.core.left_sub
    rw [D.cut.marked_size] at fit
    exact fit
  have lFit : v ≤ l := Finset.card_le_card D.cut.core.right_sub
  have size : clique T.a+(q.val+11)+1+h+l=39 := by
    have whole := (C13SmallCliqueBudget.paid T D q S.actual (by decide) avoid).1
    rw [show q.val+11=T.route.length from S.actual]
    exact whole
  have hRoom : h < 35 := by
    have min : 3 ≤ clique T.a := by unfold clique;omega
    omega
  have iFit : h ≤ 39-clique T.a-(q.val+11)-1 := by omega
  have raw : C13OddRimBudget.manuscriptFloor 39 ≤ score T.a q h l 0 0 :=
    S.budget.trans ((Nat.le_add_right (score T.a q h l c v) _).trans (C13SmallCliqueProfileNumbers.debit T.a q h l c v hFit lFit))
  have facts := numbers T.a q ⟨h,hRoom⟩
  change h ≤ 39-clique T.a-(q.val+11)-1 →
    C13OddRimBudget.manuscriptFloor 39 ≤ score T.a q h (39-clique T.a-(q.val+11)-1-h) 0 0 → _ at facts
  have balance : 39-clique T.a-(q.val+11)-1=h+l := by omega
  rw [balance,show h+l-h=l by omega] at facts
  obtain ⟨order,many,plain⟩ := facts (by omega) raw
  have disjoint : Disjoint (marked T) (light T) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂=>(Finset.mem_sdiff.mp h₂).2 h₁)
  have cover : marked T∪light T=exterior T := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have total : (exterior T).card=h+l := by rw [←cover,Finset.card_union_of_disjoint disjoint]
  have upperEdges := C13SmallCliqueDenseExterior.sparse T avoid noSix (by simpa only [total] using order) many
  rw [total] at upperEdges
  have real := S.actualBudget.trans
    (C13SmallCliqueProfileNumbers.actual_debit T.a q h l c v (G.edgeCountIn (exterior T).toList) hFit lFit)
  have tight : scoreWith T.a q h l 0 0 (G.edgeCountIn (exterior T).toList) ≤ 
      scoreWith T.a q h l 0 0 (cutoff (h+l)-1) := by
    simp only [scoreWith]
    omega
  exact (Nat.not_lt_of_ge (real.trans tight)) plain

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 40 ≤ B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order ≤ G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSix,shape⟩ :=
    C13ColourSmallCliqueProfileFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,stable,noSix,shape⟩
  by_contra! short
  have at39 : B.order=39 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact cannot at39 S noCycle noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder39
