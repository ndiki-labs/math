module
import all Odd31OrdinaryLongNumbers
import all Odd31TriangleEnds
import all Odd32CyclicExteriorRoutes
import all Odd33Threshold

namespace Erdos556External.Odd31OrdinaryLong
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase PathExtension TwoPathExtension
open Odd31OrdinaryLongNumbers Odd32LongDetoursBlock
open scoped Classical
set_option autoImplicit false

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {p q δ span : Nat} (G : SimpleGraph V) (mode : Mode),
    stock mode-1≤δ → Fintype.card V+(margin mode-3)≤4*δ →
    (∀ x,δ≤degree G.Adj x) → 17≤p → p≤60 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ a b,P.vertex a≠Q.vertex b) →
      (∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
        (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
      ∀ i j : Fin (p+1),i.val+8≤ j.val → j.val≤ i.val+span →
        G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

private theorem transfer {V : Type} [Fintype V] {p q δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (minimum : ∀ v,δ≤degree G.Adj v) (stockEnough : stock mode-1≤δ)
    (density : Fintype.card V+(margin mode-3)≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (long : 17≤p) (lo : 7≤q)
    (numeric : Budget mode p q 4 ∨ Budget mode p q 5 ∨ Budget mode p q 6) :
    Extends P ∨ OutsideExtension P Q := by
  by_cases ready : Extends P
  · exact Or.inl ready
  obtain ⟨h,room,window⟩ := OddCroppedWindowBudget.select G P Q apart ready lo
  apply extend_from_window G minimum P Q apart long lo h room (limit p q) window
  rcases numeric with b|b|b
  · exact ⟨4,by decide,by decide,by have := b.1;omega,by have := b.2;omega⟩
  · exact ⟨5,by decide,by decide,by have := b.1;omega,by have := b.2;omega⟩
  exact ⟨6,by decide,by decide,by have := b.1;omega,by have := b.2;omega⟩

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (T : OddBase G 1) (B : Bicycle T p) (close : Closer)
    (stockEnough : stock mode-1≤δ) (density : Fintype.card ↥(T.deletedᶜ)+(margin mode-3)≤4*δ)
    (ambient : 124≤Fintype.card ↥(T.deletedᶜ))
    (minimum : ∀ v,δ≤degree (G.induce T.deletedᶜ).Adj v)
    (original : ∀ v,40≤degree G.Adj v) (noCycle : ¬(labelled G).HasCycleLength 63) (maximal : Maximal B)
    (connected : ∀ D : Set ↥(T.deletedᶜ),D.ncard<links mode-1 →
      ((G.induce T.deletedᶜ).induce Dᶜ).Connected)
    (long : 17≤p) (roof : p≤60) : Extends B.standardDeleted := by
  let H := G.induce T.deletedᶜ
  let P := B.standardDeleted
  let threshold := hits mode p
  have absent := B.nonextendible maximal
  obtain ⟨enough,limitL,limitP,wide,spanRoof,choice,spacing,cells⟩ := ready mode long roof
  have recruit : Nonempty (EvenExteriorBlock.Block H P threshold) ∨
      (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph H P).Reachable v w}≤2) := by
    rcases choice with margin|⟨eq,range⟩
    · have transfer := Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right stockEnough (threshold-1))
      exact EvenExteriorBlock.recruit (threshold:=threshold) H minimum (by omega) P (margin.trans transfer) absent
    change threshold=24 at eq
    rw [eq]
    exact Odd33Threshold.recruit (threshold:=24) H (by decide) P
      (Odd31TriangleEnds.unique_low G T B range roof original maximal noCycle)
  rcases recruit with ⟨⟨block⟩⟩ | small
  swap
  · have stockLow : 39≤δ := by cases mode <;> simp only [stock] at stockEnough <;> omega
    rcases BicycleLengthBound.path_length_cases H minimum P absent small with all | few
    · change Fintype.card ↥(T.deletedᶜ)≤p+1 at all
      omega
    · omega
  obtain ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩ :=
    Odd32CyclicExteriorRoutes.route_from_block H (fun D few=>connected D (few.trans_le limitL))
      P block enough (by omega) limitP block.large wide (Or.inr spacing)
  apply close H mode stockEnough density minimum long roof Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  exact transfer H mode minimum stockEnough density P R disjoint long rlo (cells ⟨r,by omega⟩ rlo rhi)

#print axioms extend
end Erdos556External.Odd31OrdinaryLong
