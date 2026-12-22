module
import all OddTriangleShortDetours13
import all OddTriangleShortenEight13
import all Erdos556External.OddRamp83ExteriorRoutes

/-! Adapted for C125/C127 from Odd64ShortStandard (Christian Hissibini), private. The short standard path at the weakest
post-seed surplus uses the triangle-free graph and a separation of eight. -/
namespace Erdos556External.Odd35TriangleShortStandard13

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open OddRamp83ExteriorRoutes
set_option autoImplicit false

theorem close_detour {V : Type} [Fintype V] {δ p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+13≤4*δ)
    (stockRoom : p+15≤2*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : j.val=i.val+8)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    OddTriangleShortenEight13.shorten_eight G minimum margin triangleFree P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible 8
  have within : length≤8 := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := 8) (by omega) possible
  have nearEnough : 7≤length := by
    by_contra shortPath
    have extension := OddTriangleShortDetours13.extend G minimum margin stockRoom triangleFree long (by omega) P R newApart
    rcases extension with ready | outside
    · exact noStandard ready
    obtain ⟨d,one,two,U,uStart,uEnd,uApart⟩ := outside
    have eligibleLonger : eligible (length+d) :=
      ⟨by omega,U,uStart.trans start,uEnd.trans finish,uApart⟩
    have contradict : length+d≤length := Nat.le_findGreatest (by omega) eligibleLonger
    omega
  apply noStandard
  apply bridge_detour P R newApart i j (by omega) (by omega)
    (by omega)
  · rw [start]
    exact enter
  · rw [finish]
    exact leave


theorem extend {V : Type} [Fintype V] {m sectors p δ : Nat} (G : SimpleGraph V)
    (range : 35≤m) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5)
    (degreeFloor : m+5≤δ) (density : Fintype.card V+13≤4*δ)
   
    (ambient : 4*m-4≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (lower : 10≤p) (upper : p≤16) : Extends P := by
  classical
  by_contra absent
  have thresholdEq : threshold p sectors=p+2 := by
    unfold threshold
    rcases choice with rfl|rfl|rfl <;> omega
  have widthEq : width p sectors=8 := by
    unfold width
    rcases choice with rfl|rfl|rfl <;> omega
  have available : threshold p sectors-1≤p+1 := by
    rw [thresholdEq]
    omega
  have estimate : p+6≤4*(δ-(threshold p sectors-1)) := by rw [thresholdEq];omega
  rcases EvenExteriorBlock.recruit (threshold := threshold p sectors) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ready : Enough p (width p sectors) (threshold p sectors-1) := by
      rw [thresholdEq,widthEq,Enough,ite_eq_left (by decide : 8<14)]
      unfold shortCapacity
      omega
    obtain ⟨i,j,far,near,q,long,Q,apart,enter,leave⟩ :=
      EvenAdaptiveExteriorRoutes.route_from_block G
        (fun D few=>connected D (few.trans_le available)) P block
        (by omega) (Nat.min_le_right _ _) (by omega) ready
    apply absent
    exact close_detour G minimum density (by omega) triangleFree long P Q apart i j (by omega) enter leave
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd35TriangleShortStandard13
