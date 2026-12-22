module
import all C13StabilitySeparator
import all C13F0Lift
import all C13F0Stable

/-! Christian Hissibini, private. The finite-order reduction of the
stability obligation to the order-15 case and to a graph with no
admissible contraction and no two-cut with three components. -/
namespace Erdos556External.C13StabilityRecruitment

open SimpleGraph
open C13F0Transport (Kernel)
open C13ContractibleEdge (contracted)
open C13StabilitySeparator (AfterCut)
set_option autoImplicit false
universe u

def DeletionConnected {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ v,(G.induce ({v}ᶜ : Set V)).Connected

def CycleCeiling {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ {v : V} (C : G.Walk v v),C.IsCycle → C.length<13

def Admissible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (x : V) (y : ↥({x}ᶜ : Set V)),G.Adj x y.val ∧
    ({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V).ncard≤4 ∧
      DeletionConnected (contracted G x y)

def NoThreeComponents {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (x y : V),x≠y → ∀ (a b c : ↥(({x,y} : Set V)ᶜ)),
    (AfterCut G x y).connectedComponentMk a≠(AfterCut G x y).connectedComponentMk b →
    (AfterCut G x y).connectedComponentMk a≠(AfterCut G x y).connectedComponentMk c →
    (AfterCut G x y).connectedComponentMk b≠(AfterCut G x y).connectedComponentMk c →
    False

def Order15 : Prop :=
  ∀ {V : Type u} [Fintype V],Fintype.card V=15 → ∀ G : SimpleGraph V,
    DeletionConnected G → CycleCeiling G → 63<G.edgeSet.ncard → Nonempty (Kernel G)

def StopsBefore15 : Prop :=
  ∀ {V : Type u} [Fintype V],16≤Fintype.card V → Fintype.card V≤19 → ∀ G : SimpleGraph V,
    DeletionConnected G → CycleCeiling G → 5*Fintype.card V-12<G.edgeSet.ncard →
      ¬Admissible G → NoThreeComponents G → Nonempty (Kernel G)

theorem recruit (base : Order15.{u}) (terminal : StopsBefore15.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V)
    (low : 15≤Fintype.card V) (high : Fintype.card V≤19)
    (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (dense : 5*Fintype.card V-12<G.edgeSet.ncard) : Nonempty (Kernel G) := by
  classical
  have go (n : Nat) : ∀ {W : Type u} [Fintype W], Fintype.card W=n →
      15≤Fintype.card W → Fintype.card W≤19 → ∀ H : SimpleGraph W,
      DeletionConnected H → CycleCeiling H → 5*Fintype.card W-12<H.edgeSet.ncard →
        Nonempty (Kernel H) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W inst rank minOrder maxOrder H dc cc many
      by_cases first : Fintype.card W=15
      · exact base first H dc cc (by simpa [first] using many)
      have later : 16≤Fintype.card W := by omega
      by_cases move : Admissible H
      · obtain ⟨x,y,adj,few,kept⟩ := move
        let J := contracted H x y
        have size : Fintype.card ↥({x}ᶜ : Set W)=Fintype.card W-1 := by
          rw [Fintype.card_compl_set ({x} : Set W)]
          exact congrArg (Fintype.card W - ·) (Fintype.card_subtype_eq x)
        obtain ⟨budget,_,ceilingJ⟩ := C13ContractibleEdge.bp2_budget H x y adj few later many cc
        have futureDensity : 5*Fintype.card ↥({x}ᶜ : Set W)-12<J.edgeSet.ncard := by
          rw [size]
          exact budget
        obtain ⟨K⟩ := ih (n-1) (by omega) (by omega : Fintype.card ↥({x}ᶜ : Set W)=n-1)
          (by omega) (by omega) J kept ceilingJ futureDensity
        exact C13F0Lift.lift_kernel H x y adj cc K
      have stopped (x : W) (y : ↥({x}ᶜ : Set W)) (edge : H.Adj x y.val)
          (few : ({v : W | H.Adj x v ∧ H.Adj y.val v} : Set W).ncard≤4) :
          ¬DeletionConnected (contracted H x y) :=
        fun kept=>move ⟨x,y,edge,few,kept⟩
      have noThree : NoThreeComponents H :=
        C13StabilitySeparator.no_three_components_at_stop H later maxOrder many dc stopped
      exact terminal later maxOrder H dc cc many move noThree
  exact go _ rfl low high G deletion ceiling dense

#check recruit
#print axioms recruit
end Erdos556External.C13StabilityRecruitment
