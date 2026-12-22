module
import all OddTenWindowPressure
import all Odd25OrdinaryLongNumbers
import all Odd32CyclicExteriorRoutes

namespace Erdos556External.Odd25OrdinaryLong
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase PathExtension TwoPathExtension
open Odd25OrdinaryLongNumbers Odd26LongDetoursBlock
open scoped Classical
set_option autoImplicit false

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {p q δ span : Nat} (G : SimpleGraph V) (mode : Mode),
    stock mode-1≤δ → Fintype.card V+(margin mode-3)≤4*δ →
    (∀ x,δ≤degree G.Adj x) →
    (∀ D : Set V,D.ncard<links mode-1 → (G.induce Dᶜ).Connected) → 17≤p → p≤48 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ a b,P.vertex a≠Q.vertex b) →
      (∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
        (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
      ∀ i j : Fin (p+1),i.val+8≤ j.val → j.val≤ i.val+span →
        G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

private theorem select {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (long : 7≤q) :
    ∃ h : Nat,∃ room : h+3≤q,
      TwoPathExtension.fourSum
        (fun i=>PathDoubleSweep.contacts P (TwoPathExtension.firstRows Q h room i))≤limit p q := by
  by_cases special : q=10
  · subst q
    by_cases useDiagonal : OddReducedWindowBudget.limit p 10≤(4*p+40)/9
    · simpa only [limit,ite_eq_left rfl,if_true,min_eq_left useDiagonal] using
        OddReducedWindowBudget.select G P Q apart absent long
    simpa only [limit,ite_eq_left rfl,if_true,min_eq_right (by omega :
      (4*p+40)/9≤OddReducedWindowBudget.limit p 10)] using
        OddTenWindowPressure.select G P Q apart absent
  simpa only [limit,ite_eq_right special] using OddReducedWindowBudget.select G P Q apart absent long

private theorem transfer (recruit : SparseRecruitment.{0}) {V : Type} [Fintype V] {p q δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (minimum : ∀ v,δ≤degree G.Adj v) (stockEnough : stock mode-1≤δ)
    (density : Fintype.card V+(margin mode-3)≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (long : 17≤p) (lo : 7≤q)
    (numeric : Budget mode p q 4 ∨ Budget mode p q 5 ∨ Budget mode p q 6) :
    Extends P ∨ OutsideExtension P Q := by
  by_cases ready : Extends P
  · exact Or.inl ready
  obtain ⟨h,room,window⟩ := select G P Q apart ready lo
  apply extend_from_window recruit G minimum P Q apart long lo h room (limit p q) window
  rcases numeric with b|b|b
  · exact ⟨4,by decide,by decide,by have := b.1;omega,by have := b.2;omega⟩
  · exact ⟨5,by decide,by decide,by have := b.1;omega,by have := b.2;omega⟩
  exact ⟨6,by decide,by decide,by have := b.1;omega,by have := b.2;omega⟩

theorem extend (recruit : SparseRecruitment.{0}) {V : Type} [Fintype V] {p δ : Nat} (H : SimpleGraph V) (mode : Mode)
    (P : Path H.Adj (p+1)) (close : Closer)
    (stockEnough : stock mode-1≤δ) (density : Fintype.card V+(margin mode-3)≤4*δ)
    (ambient : 100≤Fintype.card V) (minimum : ∀ v,δ≤degree H.Adj v)
    (connected : ∀ D : Set V,D.ncard<links mode-1 → (H.induce Dᶜ).Connected)
    (long : 17≤p) (roof : p≤48) : Extends P := by
  by_contra absent
  let threshold := hits mode p
  obtain ⟨enough,limitL,limitP,wide,spanRoof,packing,spacing,cells⟩ := ready mode long roof
  have payment : p+6≤4*(δ-(threshold-1)) :=
    packing.trans (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right stockEnough (threshold-1)))
  rcases EvenExteriorBlock.recruit (threshold:=threshold) H minimum (by omega) P payment absent with
    ⟨⟨block⟩⟩ | small
  · obtain ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩ :=
      Odd32CyclicExteriorRoutes.route_from_block H (fun D few=>connected D (few.trans_le limitL))
        P block enough (by omega) limitP block.large wide (Or.inr spacing)
    apply absent
    apply close H mode stockEnough density minimum connected long roof Qlong P Q apart _ i j far near enter leave
    intro r rlo rhi R disjoint
    exact transfer recruit H mode minimum stockEnough density P R disjoint long rlo (cells ⟨r,by omega⟩ rlo rhi)
  have stockLow : 32≤δ := by cases mode <;> simp only [stock] at stockEnough <;> omega
  rcases BicycleLengthBound.path_length_cases H minimum P absent small with all | few <;> omega

#print axioms extend
end Erdos556External.Odd25OrdinaryLong
