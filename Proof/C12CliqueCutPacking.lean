module
import all C12CliqueExteriorPaths
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Christian Hissibini, private. Absent a four-edge ear, each
exterior vertex with two attachments reserves a disjoint group
of unattached exterior vertices. -/
namespace Erdos556External.C12CliqueCutPacking

open RamseyC12 C12ExteriorGeodesic C12CliqueExteriorPaths C12CliqueEar SimpleGraph
open scoped BigOperators
set_option autoImplicit false

noncomputable def outside {n r : Nat} (f : Fin r→Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (·∉Set.range f)

theorem outside_spec {n r : Nat} {f : Fin r→Fin n} {x : Fin n} :
    x∈outside f ↔ ∀ i,x≠f i := by
  classical
  simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h i eq=>h ⟨i,eq.symm⟩,fun h ⟨i,eq⟩=>h i eq.symm⟩

set_option maxHeartbeats 1800000 in
theorem zero_paid {n r : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (large : 36≤n) (top : n≤45) (f : Fin r→Fin n) (once : Function.Injective f)
    (noFour : ¬Nonempty (Ear G f 3 (by decide)))
    (noSix : ¬Nonempty (Ear G f 5 (by decide)))
    (ceilingAttachments : ∀ x∈outside f,(attachments G f x).card≤6) :
    8*((outside f).filter (fun x=>2≤(attachments G f x).card)).card ≤
      ((outside f).filter (fun x=>(attachments G f x).card=0)).card := by
  classical
  let H := physicalGraph G
  let R := outside f
  let A := attachments G f
  let Z := R.filter (fun x=>(A x).card=0)
  let D := R.filter (fun x=>2≤(A x).card)
  let near (x : Fin n) := (H.neighborFinset x)∩R
  have off {x : Fin n} (hx : x∈R) : ∀ i,x≠f i := outside_spec.mp hx
  have near_spec {x y : Fin n} (h : y∈near x) : H.Adj x y ∧ y∈R :=
    (Finset.mem_inter.mp h).imp_left ((SimpleGraph.mem_neighborFinset _ _ _).mp)
  have nearOf {x y : Fin n} (edge : H.Adj x y) (hy : y∈R) : y∈near x :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr edge,hy⟩
  have d_spec {x : Fin n} (hx : x∈D) : x∈R ∧ 2≤(A x).card := Finset.mem_filter.mp hx
  have z_spec {x : Fin n} (hx : x∈Z) : x∈R ∧ (A x).card=0 := Finset.mem_filter.mp hx
  have degree {x : Fin n} : 10≤(A x).card+(near x).card := by
    let mapped := (A x).map ⟨f,once⟩
    have cover : H.neighborFinset x ⊆ mapped∪near x := by
      intro y hy
      by_cases member : y∈Set.range f
      · obtain ⟨i,rfl⟩ := member
        have edge := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        have link : i∈A x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,link,rfl⟩)
      have new : y∈R := outside_spec.mpr (fun i eq=>member ⟨i,eq.symm⟩)
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy,new⟩)
    have lens := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_map,←Set.ncard_coe_finset,SimpleGraph.coe_neighborFinset] at lens
    have minimum := C12DenseCliqueAttachment.min_degree G minimal large x
    have nine : ∀ s : Fin 46,36≤s.val → 9≤step s.val := by decide +kernel
    have h : 9≤step n := nine ⟨n,by omega⟩ large
    exact (show 10≤step n+1 by omega).trans (minimum.trans lens)
  have isolated_pairs {x y z : Fin n} (hx : x∈D) (hy : y∈R) (hz : z∈R)
      (diff : x≠z) (first : H.Adj x y) (second : H.Adj y z) : z∈Z := by
    by_contra no
    have has : 0<(A z).card := by
      by_contra! empty
      exact no (Finset.mem_filter.mpr ⟨hz,by omega⟩)
    obtain ⟨a,b,labels,xa,zb⟩ := distinct_labels (d_spec hx).2 has
    exact noFour (ear_three G f (off (d_spec hx).1) (off hy) (off hz) diff first second labels xa zb)
  have single {x y z : Fin n} (hy : y∈R) (hx : x∈D) (hz : z∈D)
      (first : H.Adj y x) (second : H.Adj y z) : x=z := by
    by_contra diff
    have empty := z_spec (isolated_pairs hx hy (d_spec hz).1 diff first.symm second)
    have double := (d_spec hz).2
    omega
  have successor (x : ↥D) : ∃ y, y∈near x.val ∧ y∉D := by
    by_contra! absent
    have small : (near x.val).card≤1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      exact single (d_spec x.property).1 (absent a ha) (absent b hb) (near_spec ha).1 (near_spec hb).1)
    have low := degree (x := x.val)
    have high : (A x.val).card≤6 := ceilingAttachments x.val (d_spec x.property).1
    omega
  let pick (x : ↥D) := Classical.choose (successor x)
  have pickSpec (x : ↥D) : pick x∈near x.val ∧ pick x∉D := Classical.choose_spec (successor x)
  have pickOutside (x : ↥D) : pick x∈R := (near_spec (pickSpec x).1).2
  have pickJoin (x : ↥D) : H.Adj x.val (pick x) := (near_spec (pickSpec x).1).1
  have pickOnce : Function.Injective pick := by
    intro x y eq
    apply Subtype.ext
    exact single (pickOutside x) x.property y.property (pickJoin x).symm (eq.symm ▸ (pickJoin y).symm)
  let pool (x : ↥D) := (near (pick x)).erase x.val
  have pool_spec {x : ↥D} {z : Fin n} (h : z∈pool x) : z≠x.val ∧ H.Adj (pick x) z ∧ z∈R :=
    (Finset.mem_erase.mp h).imp_right near_spec
  have toZ (x : ↥D) : pool x⊆Z := by
    intro z member
    obtain ⟨apart,hit,hz⟩ := pool_spec member
    exact isolated_pairs x.property (pickOutside x) hz apart.symm (pickJoin x) hit
  have poolSize (x : ↥D) : 8≤(pool x).card := by
    have few : (A (pick x)).card≤1 := by
      by_contra! many
      exact (pickSpec x).2 (Finset.mem_filter.mpr ⟨pickOutside x,many⟩)
    have enough := degree (x := pick x)
    have includes := nearOf (pickJoin x).symm (d_spec x.property).1
    change 8≤((near (pick x)).erase x.val).card
    rw [Finset.card_erase_of_mem includes]
    omega
  have disjointPool : ((Finset.univ : Finset ↥D) : Set ↥D).PairwiseDisjoint pool := by
    intro x _ y _ distinct
    apply Finset.disjoint_left.mpr
    intro z hx hy
    have zInZ := z_spec (toZ x hx)
    have xx : x.val≠y.val := fun e=>distinct (Subtype.ext e)
    have pp : pick x≠pick y := fun e=>distinct (pickOnce e)
    have escape (t : ↥D) (u : ↥D) : t.val≠pick u := fun e=>(pickSpec u).2 (e ▸ t.property)
    have first := pool_spec hx
    have second := pool_spec hy
    have left : pick x≠z := (first.2.1.ne)
    have right : pick y≠z := (second.2.1.ne)
    let v : Fin 5→Fin n := ![x.val,pick x,z,pick y,y.val]
    have vOnce : Function.Injective v := by
      intro a b eq
      have xz := first.1.symm
      have yz := second.1.symm
      have xLeft : pick x≠x.val := (escape x x).symm
      have xRight : pick y≠x.val := (escape x y).symm
      have yLeft : pick x≠y.val := (escape y x).symm
      have yRight : pick y≠y.val := (escape y y).symm
      fin_cases a <;> fin_cases b <;> simp_all [v]
    have vOff : ∀ i j,v i≠f j := by
      intro i
      fin_cases i
      · exact off (d_spec x.property).1
      · exact off (pickOutside x)
      · exact off zInZ.1
      · exact off (pickOutside y)
      exact off (d_spec y.property).1
    have vLink : ∀ i j : Fin 5,j.val=i.val+1 → G.adj (v i) (v j)=true := by
      intro i j next
      have jTop := j.isLt
      fin_cases i
      · have eq : j=1 := Fin.ext (by exact next)
        subst j
        exact pickJoin x
      · have eq : j=2 := Fin.ext (by exact next)
        subst j
        exact first.2.1
      · have eq : j=3 := Fin.ext (by exact next)
        subst j
        exact second.2.1.symm
      · have eq : j=4 := Fin.ext (by exact next)
        subst j
        exact (pickJoin y).symm
      change j.val=5 at next
      omega
    have yAttached : 0<(A y.val).card := Nat.lt_of_lt_of_le (by decide) (d_spec y.property).2
    obtain ⟨a,b,labels,xa,yb⟩ := distinct_labels (d_spec x.property).2 yAttached
    obtain ⟨E⟩ := ear_five G f v vOnce vOff vLink labels xa yb
    exact noSix ⟨E⟩
  have paid : 8*D.card≤Z.card := by
    have each : ∑ x : ↥D,8 ≤ ∑ x : ↥D,(pool x).card := Finset.sum_le_sum (fun x _=>poolSize x)
    have packed : (Finset.univ.biUnion pool).card≤Z.card := Finset.card_le_card (by
      intro z member
      obtain ⟨x,_,inPool⟩ := Finset.mem_biUnion.mp member
      exact toZ x inPool)
    rw [Finset.card_biUnion disjointPool] at packed
    have total := each.trans packed
    simpa [Nat.mul_comm] using total
  exact paid

theorem cut_bound {n r : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (large : 36≤n) (top : n≤45) (f : Fin r→Fin n) (once : Function.Injective f)
    (noFour : ¬Nonempty (Ear G f 3 (by decide)))
    (noSix : ¬Nonempty (Ear G f 5 (by decide)))
    (ceilingAttachments : ∀ x∈outside f,(attachments G f x).card≤6) :
    ∑ x∈outside f,(attachments G f x).card ≤ (outside f).card := by
  classical
  let R := outside f
  let A := attachments G f
  let Z := R.filter (fun x=>(A x).card=0)
  let D := R.filter (fun x=>2≤(A x).card)
  have paid : 8*D.card≤Z.card := zero_paid G minimal large top f once noFour noSix ceilingAttachments
  have row (x : Fin n) (hx : x∈R) :
      (A x).card+(if (A x).card=0 then 1 else 0)≤1+(if 2≤(A x).card then 5 else 0) := by
    have high := ceilingAttachments x hx
    split_ifs <;> omega
  have bound := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at bound
  have sumZ : ∑ x∈R,(if (A x).card=0 then 1 else 0)=Z.card := by
    rw [←Finset.sum_filter]
    simp [Z]
  have sumD : ∑ x∈R,(if 2≤(A x).card then 5 else 0)=D.card*5 := by
    rw [←Finset.sum_filter]
    simp [D]
  rw [sumZ,sumD] at bound
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  exact show ∑ x∈R,(A x).card≤R.card by omega

#print axioms zero_paid
#print axioms cut_bound

end Erdos556External.C12CliqueCutPacking
