module
import all C22PrefixFanRecruit
import all C22WeakDetourExclusion

namespace Erdos556External.C22WeakDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C32WeakDetourData
open scoped Classical
set_option autoImplicit false
universe u

def Selector (q : Nat) : Prop :=
  ∀ B C : Finset (Core q),ValidProfile B→ValidProfile C→eligible B C→C22WeakDetourData.Certificate B C

theorem directional {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (qLo : 5≤q) (qHi : q≤6) (catalog : Selector q)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 16≤δ) (credit : 20≤δ+surplus) (heavy : 38≤2*δ+surplus)
    (order : 32≤Fintype.card V)
    (long : 16≤p) (roof : p≤19) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (prefixCap : q=5 → (∑ i : Fin q,contacts P (Q.vertex i.castSucc))≤p+1) : Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,far,b,c,different,bi,bj,ci,cj⟩ :=
    C22PrefixFanRecruit.recruit qLo qHi G minimum margin credit heavy long P Q apart prefixCap standard detour
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  let tagset (z : Exterior P Q apart) : Finset (Core q) :=
    (Finset.univ : Finset (Core q)).filter (fun k=>G.Adj (Q.vertex k) z.val.val)
  have actual (z : Exterior P Q apart) (k : Core q) :
      k∈tagset z ↔ G.Adj (Q.vertex k) z.val.val := by simp [tagset]
  have separated : i.castSucc≠j.castSucc := by
    intro eq
    have same := congrArg (fun k : Core q=>k.val) eq
    change i.val=j.val at same
    omega
  have two (z : Exterior P Q apart)
      (izh : G.Adj (Q.vertex i.castSucc) z.val.val) (jzh : G.Adj (Q.vertex j.castSucc) z.val.val) :
      ({i.castSucc,j.castSucc} : Finset (Core q))⊆tagset z := by
    intro k belongs
    rcases Finset.mem_insert.mp belongs with same|last
    · rw [same]
      exact (actual z _).mpr izh
    rw [Finset.mem_singleton.mp last]
    exact (actual z _).mpr jzh
  have valid (z : Exterior P Q apart)
      (izh : G.Adj (Q.vertex i.castSucc) z.val.val) (jzh : G.Adj (Q.vertex j.castSucc) z.val.val) :
      ValidProfile (tagset z) := by
    have ordered : 2≤(tagset z).card := by
      have count := Finset.card_le_card (two z izh jzh)
      simpa [separated] using count
    have bound := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift z.val z.property
    change 2*contacts Q z.val.val≤q+2 at bound
    have same : contacts Q z.val.val=(tagset z).card := by
      change Fintype.card {a : Core q // G.Adj z.val.val (Q.vertex a)}=(tagset z).card
      rw [←Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun a=>⟨a.val,(actual z _).mpr a.property.symm⟩
          invFun := fun a=>⟨a.val,((actual z _).mp a.property).symm⟩
          left_inv := fun _=>rfl
          right_inv := fun _=>rfl }
    rw [same] at bound
    refine ⟨ordered,bound,?_⟩
    intro x hx y hy next
    exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
      T z.val z.property x y next ((actual z x).mp hx).symm ((actual z y).mp hy).symm)
  have common : eligible (tagset b) (tagset c) := by
    have incl : ({i.castSucc,j.castSucc} : Finset (Core q))⊆
        ((tagset b∩tagset c).filter fun k=>k.val<q) := by
      intro k present
      have inside : k.val<q := by
        rcases Finset.mem_insert.mp present with same|last
        · rw [same]
          exact i.isLt
        rw [Finset.mem_singleton.mp last]
        exact j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨two b bi bj present,two c ci cj present⟩,inside⟩
    unfold eligible
    simpa [separated] using Finset.card_le_card incl
  exact C22WeakDetourExclusion.exclude G minimum margin stock credit heavy order long roof qHi P Q apart standard detour b c
    different (tagset b) (tagset c) (actual b) (actual c) (catalog _ _ (valid b bi bj) (valid c ci cj) common)

#print axioms directional
end Erdos556External.C22WeakDetour
