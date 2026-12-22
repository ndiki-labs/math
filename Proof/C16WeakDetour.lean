module
import all C32GlobalFanRecruit
import all C16EdgeCertificates

namespace Erdos556External.C16WeakDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C32WeakDetourData
open scoped Classical
set_option autoImplicit false
universe u

def Selector (q : Nat) : Prop :=
  ∀ B C : Finset (Core q),ValidProfile B→ValidProfile C→eligible B C→C16WeakDetourData.Certificate B C

section
variable {V : Type u} [Fintype V] {p q : Nat} {G : SimpleGraph V}

private def backward (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) :=
  ⟨fun i=>Q.vertex i.rev, Q.injective.comp Fin.rev_injective,by
    intro k
    change G.Adj (Q.vertex (Fin.castSucc (n:=q) k).rev) (Q.vertex (Fin.succ (n:=q) k).rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (Q.step (Fin.rev (n:=q) k)).symm⟩

private theorem restore (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (extended : OutsideExtension P (backward Q)) : OutsideExtension P Q := by
  obtain ⟨d,positive,small,R,first,last,apart⟩ := extended
  change R.vertex 0 = Q.vertex (Fin.rev 0) at first
  change R.vertex (Fin.last (q+d)) = Q.vertex (Fin.last q).rev at last
  rw [Fin.rev_zero] at first
  rw [Fin.rev_last] at last
  refine ⟨d,positive,small,backward R,?_,?_,fun i j=>apart i j.rev⟩
  · change R.vertex (Fin.rev 0) = Q.vertex 0
    rwa [Fin.rev_zero]
  change R.vertex (Fin.last (q+d)).rev = Q.vertex (Fin.last q)
  rwa [Fin.rev_last]

end

private theorem directional {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (qLo : 5≤q) (qHi : q≤6) (catalog : Selector q)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 11≤δ) (credit : 15≤δ+surplus) (heavy : 27≤2*δ+surplus)
    (order : 31≤Fintype.card V)
    (long : 10≤p) (roof : p≤13) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j)

    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (i j : Core q) (far : i.val+1<j.val) (before : j.val<q)
    (b c : Exterior P Q apart) (shared : C32GlobalFanRecruit.Witnesses i j b c) : False := by
  classical
  obtain ⟨different,bi,bj,ci,cj⟩ := shared
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  let tagset (z : Exterior P Q apart) : Finset (Core q) :=
    (Finset.univ : Finset (Core q)).filter (fun k=>G.Adj (Q.vertex k) z.val.val)
  have actual (z : Exterior P Q apart) (k : Core q) :
      k∈tagset z ↔ G.Adj (Q.vertex k) z.val.val := by simp [tagset]
  have separated : i≠j := by
    intro eq
    have same := congrArg (fun k : Core q=>k.val) eq
    change i.val=j.val at same
    omega
  have two (z : Exterior P Q apart)
      (izh : G.Adj (Q.vertex i) z.val.val) (jzh : G.Adj (Q.vertex j) z.val.val) :
      ({i,j} : Finset (Core q))⊆tagset z := by
    intro k belongs
    rcases Finset.mem_insert.mp belongs with same|last
    · rw [same]
      exact (actual z _).mpr izh
    rw [Finset.mem_singleton.mp last]
    exact (actual z _).mpr jzh
  have valid (z : Exterior P Q apart)
      (izh : G.Adj (Q.vertex i) z.val.val) (jzh : G.Adj (Q.vertex j) z.val.val) :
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
    have incl : ({i,j} : Finset (Core q))⊆
        ((tagset b∩tagset c).filter fun k=>k.val<q) := by
      intro k present
      have inside : k.val<q := by
        rcases Finset.mem_insert.mp present with same|last
        · rw [same]
          exact lt_of_lt_of_le (show i.val<j.val by omega) (by omega)
        rw [Finset.mem_singleton.mp last]
        exact before
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨two b bi bj present,two c ci cj present⟩,inside⟩
    unfold eligible
    simpa [separated] using Finset.card_le_card incl
  exact C16WeakDetourExclusion.exclude G minimum margin stock credit heavy order long roof qHi P Q apart standard detour b c
    different (tagset b) (tagset c) (actual b) (actual c) (catalog _ _ (valid b bi bj) (valid c ci cj) common)

theorem extend {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (qLo : 5≤q) (qHi : q≤6) (catalog : Selector q)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 11≤δ) (credit : 15≤δ+surplus) (heavy : 27≤2*δ+surplus)
    (order : 31≤Fintype.card V)
    (long : 10≤p) (roof : p≤13) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (recruit : ¬Extends P → ¬OutsideExtension P Q →
      ∃ i j : Core q, i.val+1<j.val ∧ (0 < i.val ∨ j.val<q) ∧
        ∃ b c : Exterior P Q apart, C32GlobalFanRecruit.Witnesses i j b c) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,far,within,b,c,shared⟩ :=
    recruit standard detour
  have run := directional G qLo qHi catalog minimum margin stock credit heavy order long roof P
  rcases within with inside|early
  · let clean := fun (a : Fin (p+1)) (x : Fin (q+1))=>apart a x.rev
    let flip (t : Exterior P Q apart) : Exterior P (backward Q) clean :=
      ⟨t.val,fun j=>t.property j.rev⟩
    obtain ⟨ne,bi,bj,ci,cj⟩ := shared
    have dist : j.rev.val + 1 < i.rev.val := by
      simp only [Fin.val_rev]
      omega
    have prev : i.rev.val<q := by
      simp only [Fin.val_rev]
      omega
    apply run (backward Q) clean standard (fun h=>detour (restore P Q h)) j.rev i.rev dist prev (flip b) (flip c)
    refine ⟨fun eq=>ne (Subtype.ext (show b.val = c.val from (congrArg (fun t : Exterior P (backward Q) clean => t.val) eq))),?_,?_,?_,?_⟩
    · simpa [backward,flip] using bj
    · simpa [backward,flip] using bi
    · simpa [backward,flip] using cj
    · simpa [backward,flip] using ci
  exact run Q apart standard detour i j far early b c shared

#print axioms extend
end Erdos556External.C16WeakDetour
