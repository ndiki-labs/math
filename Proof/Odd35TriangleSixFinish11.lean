module
import all OddTriangleSixDetour12
import all Odd35TriangleSixBudget11
import all Odd35TriangleSixNoFans11
import all Odd35TriangleSixMask11

namespace Erdos556External.Odd35TriangleSixFinish11
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35TriangleOrder11 (labelled)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

private theorem enough_members (f : Nat→Bool) (n i j : Nat)
    (hi : i<n) (hj : j<n) (ne : i≠j) (fi : f i=true) (fj : f j=true) :
    2≤((List.range n).filter f).length := by
  classical
  let L := (List.range n).filter f
  have ha : i∈L := List.mem_filter.mpr ⟨List.mem_range.mpr hi,fi⟩
  have hb : j∈L := List.mem_filter.mpr ⟨List.mem_range.mpr hj,fj⟩
  have included : ({i,j} : Finset Nat)⊆L.toFinset := by
    intro k member
    rcases Finset.mem_insert.mp member with rfl|single
    · exact List.mem_toFinset.mpr ha
    rw [Finset.mem_singleton] at single
    exact List.mem_toFinset.mpr (single.symm ▸ hb)
  have bound := Finset.card_le_card included
  rw [Finset.card_pair ne,List.toFinset_card_of_nodup ((show (List.range n).Nodup from List.nodup_range).filter f)] at bound
  exact bound

private theorem charge_mid {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (i j : Fin 7)
    (edge : G.Adj (Q.vertex i) (Q.vertex j))
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) :
    contacts Q (Q.vertex i)+contacts Q (Q.vertex j)≤7 := by
  classical
  let S (i : Fin 7) := (Finset.univ : Finset (Fin 7)).filter (fun j=>G.Adj (Q.vertex i) (Q.vertex j))
  have disjoint : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro k hi hj
    exact free (Q.vertex k) _ _ ((Finset.mem_filter.mp hi).2).symm ((Finset.mem_filter.mp hj).2).symm edge
  have bound := Finset.card_le_univ (S i∪S j)
  have size (k : Fin 7) : (S k).card=contacts Q (Q.vertex k) := (Fintype.card_subtype _).symm
  rw [Finset.card_union_of_disjoint disjoint,size,size,Fintype.card_fin] at bound
  exact bound

private theorem charge_one {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (x : V)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) : contacts Q x≤4 := by
  classical
  let v (i : Fin 7) := if G.Adj x (Q.vertex i) then 1 else 0
  have count : contacts Q x=v 0+v 1+v 2+v 3+v 4+v 5+v 6 := by
    unfold contacts
    rw [Fintype.card_subtype,Finset.card_filter]
    have all : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
    simp [all,v,Nat.add_assoc]
  have pair (i : Fin 6) : v i.castSucc+v i.succ≤1 := by
    by_cases first : G.Adj x (Q.vertex i.castSucc)
    · have last : ¬G.Adj x (Q.vertex i.succ) := fun adj=>free x _ _ first adj (Q.step i)
      simp [v,first,last]
    by_cases last : G.Adj x (Q.vertex i.succ) <;> simp [v,first,last]
  have alone : v 6≤1 := by unfold v;split <;> decide
  have x0 := pair 0
  have x2 := pair 2
  have x4 := pair 4
  change v 0+v 1≤1 at x0
  change v 2+v 3≤1 at x2
  change v 4+v 5≤1 at x4
  omega

private theorem labeledOld {V : Type u} {p k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (extra : Fin k→Exterior P Q apart) (i : Fin (7+k)) (old : i.val<7) :
    (labelled P Q apart extra i).val=Q.vertex ⟨i.val,old⟩ := by
  have eq : i=(⟨i.val,old⟩ : Fin 7).castAdd k := Fin.ext rfl
  calc
    _=(labelled P Q apart extra ((⟨i.val,old⟩ : Fin 7).castAdd k)).val :=
      congrArg (fun j=>(labelled P Q apart extra j).val) eq
    _=Q.vertex ⟨i.val,old⟩ := by
      change ((Fin.addCases (liftOutside P Q apart).vertex (fun j=>(extra j).val)
        ((⟨i.val,old⟩ : Fin 7).castAdd k)) : Outside P).val=Q.vertex ⟨i.val,old⟩
      rw [Fin.addCases_left]
      rfl

private theorem augmentedEdges {V : Type u} {p k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin k→Exterior P Q apart)
    (E : Odd35TriangleSixCertificates11.Edge (7+k)) (u v : Fin (7+k))
    (known : ∀ i j,E i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val)
    (edge : G.Adj (labelled P Q apart extra u).val (labelled P Q apart extra v).val) :
    ∀ i j,Odd35TriangleSixCertificates11.augment E u v i j=true →
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  intro i j data
  rcases Bool.or_eq_true_iff.mp data with old|new
  · exact known i j old
  rcases (of_decide_eq_true new : (i=u ∧ j=v) ∨ (i=v ∧ j=u)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  exact edge.symm

private theorem center_covers {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (i j : Fin 7)
    (edge : G.Adj (Q.vertex i) (Q.vertex j))
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (full : 7≤contacts Q (Q.vertex i)+contacts Q (Q.vertex j)) :
    ∀ t,G.Adj (Q.vertex i) (Q.vertex t) ∨ G.Adj (Q.vertex j) (Q.vertex t) := by
  classical
  let S (i : Fin 7) := (Finset.univ : Finset (Fin 7)).filter (fun j=>G.Adj (Q.vertex i) (Q.vertex j))
  have disjoint : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro k hi hj
    exact free (Q.vertex k) _ _ ((Finset.mem_filter.mp hi).2).symm ((Finset.mem_filter.mp hj).2).symm edge
  have complete : S i∪S j=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have size (k : Fin 7) : (S k).card=contacts Q (Q.vertex k) := (Fintype.card_subtype _).symm
    rw [Finset.card_union_of_disjoint disjoint,size,size,Finset.card_univ,Fintype.card_fin]
    exact full
  intro t
  have inside : t∈S i∪S j := by rw [complete]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp inside with a|b
  · exact Or.inl (Finset.mem_filter.mp a).2
  exact Or.inr (Finset.mem_filter.mp b).2

theorem reject_fan {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ)
    (stock : p+16≤2*δ) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) (h : Fin 4)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h.val (by omega) r).val z.val.val) 2) :
    False := by
  classical
  let Z := Exterior P Q apart
  let T := liftOutside P Q apart
  let b := fan.vertices 0
  let c := fan.vertices 1
  let qAt (r : Fin 4) : Fin 7 := ⟨h.val+r.val,by omega⟩
  let a := Odd35TriangleSixMask11.mask G Q b.val.val
  let d := Odd35TriangleSixMask11.mask G Q c.val.val
  have hi (w : Z) := Odd35TriangleSixMask11.limit G Q w.val.val
  have bit (w : Z) (i : Fin 7) : (Odd35TriangleSixMask11.mask G Q w.val.val).testBit i.val=true ↔
      G.Adj w.val.val (Q.vertex i) := Odd35TriangleSixMask11.bit G Q w.val.val i
  have counted (w : Z) : (Odd35TriangleSixSecondTable11.shapeList
      (Odd35TriangleSixMask11.mask G Q w.val.val)).length=contacts Q w.val.val :=
    Odd35TriangleSixMask11.count G Q w.val.val
  have both (r : Fin 2) : G.Adj (fan.vertices r).val.val (Q.vertex (qAt fan.first)) ∧
      G.Adj (fan.vertices r).val.val (Q.vertex (qAt fan.last)) := ⟨(fan.starts r).symm,(fan.ends r).symm⟩
  have legal (r : Fin 2) :
      Odd35TriangleSixSecondTable11.allowedShape (Odd35TriangleSixMask11.mask G Q (fan.vertices r).val.val)=true := by
    unfold Odd35TriangleSixSecondTable11.allowedShape
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact enough_members _ 7 _ _ (qAt fan.first).isLt (qAt fan.last).isLt
        (by have gap:=fan.gap; change h.val+fan.first.val≠h.val+fan.last.val;omega)
        ((bit (fan.vertices r) _).mpr (both r).1) ((bit (fan.vertices r) _).mpr (both r).2)
    apply List.all_eq_true.mpr
    intro i hi
    have bound := List.mem_range.mp hi
    have no : ¬((Odd35TriangleSixMask11.mask G Q (fan.vertices r).val.val).testBit i=true ∧
        (Odd35TriangleSixMask11.mask G Q (fan.vertices r).val.val).testBit (i+1)=true) := by
      rintro ⟨left,right⟩
      have x := (bit (fan.vertices r) ⟨i,by omega⟩).mp left
      have y := (bit (fan.vertices r) ⟨i+1,by omega⟩).mp right
      apply ShortWindowDetours.no_lifted_extension P Q apart noDetour
      exact CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ link=>link.symm) T
        (fan.vertices r).val (fan.vertices r).property ⟨i,by omega⟩ ⟨i+1,by omega⟩ rfl x y
    cases x : (Odd35TriangleSixMask11.mask G Q (fan.vertices r).val.val).testBit i <;>
      cases y : (Odd35TriangleSixMask11.mask G Q (fan.vertices r).val.val).testBit (i+1) <;>
        simp_all
  obtain ⟨lower,_⟩ := Odd35TriangleSixBudget11.cover G minimum margin free P Q apart noStandard noDetour
    h.val (by omega) fan
  have centerAdj : G.Adj (Q.vertex (qAt 1)) (Q.vertex (qAt 2)) := Q.step ⟨h.val+1,by omega⟩
  have midpoint := charge_mid G Q (qAt 1) (qAt 2) centerAdj free
  change 13≤contacts Q b.val.val+contacts Q c.val.val+
    contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at lower
  have total : 6≤(Odd35TriangleSixSecondTable11.shapeList a).length+
      (Odd35TriangleSixSecondTable11.shapeList d).length := by
    change 6≤(Odd35TriangleSixSecondTable11.shapeList (Odd35TriangleSixMask11.mask G Q b.val.val)).length+
      (Odd35TriangleSixSecondTable11.shapeList (Odd35TriangleSixMask11.mask G Q c.val.val)).length
    rw [counted b,counted c]
    omega
  have overlap : 2≤((List.range 4).filter (fun i=>Nat.testBit a (h.val+i) && Nat.testBit d (h.val+i))).length := by
    exact enough_members _ 4 _ _ fan.first.isLt fan.last.isLt (by have := fan.gap;omega)
      (Bool.and_eq_true_iff.mpr ⟨(bit b (qAt fan.first)).mpr (both 0).1,
        (bit c (qAt fan.first)).mpr (both 1).1⟩)
      (Bool.and_eq_true_iff.mpr ⟨(bit b (qAt fan.last)).mpr (both 0).2,
        (bit c (qAt fan.last)).mpr (both 1).2⟩)
  have checked := Odd35TriangleSixSecondTable11.checked a d h.val (hi b) (hi c) h.isLt (legal 0) (legal 1)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true total,decide_eq_true overlap⟩)
  have distinct : b≠c := fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
  cases picked : Odd35TriangleSixSecondTable11.data a d h.val with
  | impossible cert =>
    let extra (j : Fin 2) : Z := if j=0 then b else c
    have once : Function.Injective extra := by
      intro i j equal
      have opts (k : Fin 2) : k=0∨k=1 := by omega
      rcases opts i with rfl|rfl <;> rcases opts j with rfl|rfl <;>
        simp_all [extra,Ne.symm distinct]
    have stepMatch := Odd35TriangleSixMask11.baseEdges G P Q apart extra (by decide)
      b c (by simp [extra]) (by simp [extra])
    have finish : Odd35TriangleSixCertificates11.check (n:=2)
        (Odd35TriangleSixSecondTable11.base a d) (Odd35TriangleSixSecondTable11.permission a d h.val) cert=true := by
      simpa only [Odd35TriangleSixSecondTable11.verified,picked] using checked
    apply Odd35TriangleSixCertificates11.realize G P Q apart extra once free noDetour cert _ _ stepMatch _ finish
    intro i j t allowed
    obtain ⟨small,iAt,jAt,tOld⟩ := (of_decide_eq_true allowed :
      (Odd35TriangleSixSecondTable11.shapeList a).length+(Odd35TriangleSixSecondTable11.shapeList d).length=6 ∧
        i.val=h.val+1 ∧ j.val=h.val+2 ∧ t.val<7)
    have bcFull : contacts Q b.val.val+contacts Q c.val.val=6 := by
      change (Odd35TriangleSixSecondTable11.shapeList (Odd35TriangleSixMask11.mask G Q b.val.val)).length+
        (Odd35TriangleSixSecondTable11.shapeList (Odd35TriangleSixMask11.mask G Q c.val.val)).length=6 at small
      rwa [counted b,counted c] at small
    have covered := center_covers G Q (qAt 1) (qAt 2) centerAdj free (by omega)
    rw [labeledOld G P Q apart extra i (by omega),labeledOld G P Q apart extra j (by omega),
      labeledOld G P Q apart extra t tOld]
    have iReal : (⟨i.val,by omega⟩ : Fin 7)=qAt 1 := Fin.ext iAt
    have jReal : (⟨j.val,by omega⟩ : Fin 7)=qAt 2 := Fin.ext jAt
    rw [iReal,jReal]
    exact covered _
  | shifted shift =>
    -- The selected window may differ from the window that recruited the two fans.
    have shiftChecked : Odd35TriangleSixSecondTable11.checkShift a d shift=true := by
      simpa only [Odd35TriangleSixSecondTable11.verified,picked] using checked
    unfold Odd35TriangleSixSecondTable11.checkShift at shiftChecked
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at shiftChecked
    obtain ⟨⟨⟨⟨separate,⟨a1,a2⟩⟩,⟨d1,d2⟩⟩,parity⟩,routes⟩ := shiftChecked
    let R := firstRows T shift.h.val (by omega)
    let mid (r : Fin 4) : Fin 7 := ⟨shift.h.val+r.val,by omega⟩
    let W : FourRowNonconsecutive.Witnesses (fun (r : Fin 4) (z : Z)=>G.Adj (R r).val z.val.val) 2 :=
      ⟨shift.first,shift.last,separate,fan.vertices,fan.distinct,fun i=>by
        have alternatives : i=0 ∨ i=1 := by omega
        rcases alternatives with rfl|rfl
        · exact ((bit b (mid shift.first)).mp a1).symm
        exact ((bit c (mid shift.first)).mp d1).symm,fun i=>by
        have alternatives : i=0 ∨ i=1 := by omega
        rcases alternatives with rfl|rfl
        · exact ((bit b (mid shift.last)).mp a2).symm
        exact ((bit c (mid shift.last)).mp d2).symm⟩
    obtain ⟨_,losing⟩ := Odd35TriangleSixBudget11.cover G minimum margin free P Q apart noStandard noDetour
      shift.h.val (by omega) W
    have centerStep : G.Adj (Q.vertex (mid 1)) (Q.vertex (mid 2)) := Q.step ⟨shift.h.val+1,by omega⟩
    have midBound := charge_mid G Q (mid 1) (mid 2) centerStep free
    let source := shift.source
    let raw := (Finset.univ : Finset Z).filter (fun x=>G.Adj (Q.vertex source) x.val.val)
    let available := (raw.erase b).erase c
    have minRaw : 3≤raw.card := by
      let s : Outside P := ⟨Q.vertex source,fun i=>apart i source⟩
      have toP := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex source) (fun i=>apart i source)
      have within := charge_one G Q (Q.vertex source) free
      have count := ShortWindowDetours.exterior_contacts G P Q apart s
      have sum := ShortWindowDetours.two_path_degree_split G P Q apart s
      change outsideContacts T s=Nat.card {z : Z // G.Adj (Q.vertex source) z.val.val} at count
      rw [Nat.card_eq_fintype_card] at count
      change degree G.Adj (Q.vertex source)=contacts P (Q.vertex source)+contacts Q (Q.vertex source)+
        outsideContacts T s at sum
      have rawCard : Fintype.card {z : Z // G.Adj (Q.vertex source) z.val.val}=raw.card :=
        (fanFact% Erdos556External.TwoPathExtension.filter_card) _
      have minDegree := minimum (Q.vertex source)
      omega
    have outsideCharge : raw.card≤available.card+
        (if G.Adj (Q.vertex source) b.val.val then 1 else 0)+
        (if G.Adj (Q.vertex source) c.val.val then 1 else 0) := by
      by_cases hb : G.Adj (Q.vertex source) b.val.val
      · have bIn : b∈raw := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
        by_cases hc : G.Adj (Q.vertex source) c.val.val
        · have cIn : c∈raw.erase b := Finset.mem_erase.mpr ⟨Ne.symm distinct,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
          simp only [hb,hc,ite_true,available,Finset.card_erase_of_mem bIn,Finset.card_erase_of_mem cIn]
          omega
        have cOut : c∉raw.erase b := fun mem=>hc (Finset.mem_filter.mp (Finset.mem_erase.mp mem).2).2
        simp only [available,Finset.erase_eq_of_notMem cOut,Finset.card_erase_of_mem bIn,if_pos hb,if_neg hc]
        omega
      have bOut : b∉raw := fun mem=>hb (Finset.mem_filter.mp mem).2
      by_cases hc : G.Adj (Q.vertex source) c.val.val
      · have cIn : c∈raw := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
        simp only [available,Finset.erase_eq_of_notMem bOut,Finset.card_erase_of_mem cIn,if_neg hb,if_pos hc]
        omega
      have cOut : c∉raw := fun mem=>hc (Finset.mem_filter.mp mem).2
      simp [available,Finset.erase_eq_of_notMem bOut,Finset.erase_eq_of_notMem cOut,hb,hc]
    have sparse (w : Z) : contacts Q w.val.val≤4 := by
      have bound := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P) T
        (ShortWindowDetours.no_lifted_extension P Q apart noDetour) w.val w.property
      change 2*contacts Q w.val.val≤8 at bound
      omega
    have forbid (w : Z) (full : 4≤contacts Q w.val.val) (odd : source.val%2=1) :
        ¬G.Adj (Q.vertex source) w.val.val := by
      obtain ⟨w0,w2,w4,_⟩ := OddTriangleSixDetour12.four_hits_even G P Q apart noDetour w full
      have choices : source=1 ∨ source=3 ∨ source=5 := by
        have bound := source.isLt
        have idx : source.val=1 ∨ source.val=3 ∨ source.val=5 := by omega
        rcases idx with a|b|c
        · exact Or.inl (Fin.ext a)
        · exact Or.inr (Or.inl (Fin.ext b))
        exact Or.inr (Or.inr (Fin.ext c))
      by_cases s1 : source=1
      · rw [s1]
        exact fun edge=>free _ _ _ (Q.step 0) w0.symm edge
      by_cases s3 : source=3
      · rw [s3]
        exact fun edge=>free _ _ _ (Q.step 2) w2.symm edge
      have s5 : source=5 := by tauto
      rw [s5]
      exact fun edge=>free _ _ _ (Q.step 4) w4.symm edge
    have combined : contacts Q b.val.val+contacts Q c.val.val+
        (if G.Adj (Q.vertex source) b.val.val then 1 else 0)+
        (if G.Adj (Q.vertex source) c.val.val then 1 else 0)≤8 := by
      have sb := sparse b
      have sc := sparse c
      by_cases many : 6<contacts Q b.val.val+contacts Q c.val.val
      · have odd : source.val%2=1 := by
          apply parity
          change 6<(Odd35TriangleSixSecondTable11.shapeList
            (Odd35TriangleSixMask11.mask G Q b.val.val)).length+
              (Odd35TriangleSixSecondTable11.shapeList (Odd35TriangleSixMask11.mask G Q c.val.val)).length
          rw [counted b,counted c]
          exact many
        by_cases fullB : 4≤contacts Q b.val.val
        · by_cases fullC : 4≤contacts Q c.val.val
          · simp [forbid b fullB odd,forbid c fullC odd]
            omega
          have cap : (if G.Adj (Q.vertex source) c.val.val then 1 else 0)≤1 := by split <;> decide
          rw [if_neg (forbid b fullB odd)]
          omega
        have fullC : 4≤contacts Q c.val.val := by omega
        have cap : (if G.Adj (Q.vertex source) b.val.val then 1 else 0)≤1 := by split <;> decide
        rw [if_neg (forbid c fullC odd)]
        omega
      have capB : (if G.Adj (Q.vertex source) b.val.val then 1 else 0)≤1 := by split <;> decide
      have capC : (if G.Adj (Q.vertex source) c.val.val then 1 else 0)≤1 := by split <;> decide
      omega
    have missed (z : Z) (inAvailable : z∈available) (r : Fin 4) :
        ¬G.Adj (gapRows T shift.h.val (by omega) b.val c.val r).val z.val.val := by
      intro edge
      obtain ⟨zc,hz⟩ := Finset.mem_erase.mp inAvailable
      obtain ⟨zb,zRaw⟩ := Finset.mem_erase.mp hz
      have sourceEdge := (Finset.mem_filter.mp zRaw).2
      let extra (i : Fin 3) : Z := if i=0 then b else if i=1 then c else z
      have once : Function.Injective extra := by
        intro i j eq
        have options (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
        rcases options i with rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl <;>
          simp_all [extra,Ne.symm distinct,Ne.symm zb,Ne.symm zc]
      have known := Odd35TriangleSixMask11.baseEdges G P Q apart extra (by decide) b c
        (by simp [extra]) (by simp [extra])
      have zLabel : (labelled P Q apart extra 9).val=z.val.val := by
        change (labelled P Q apart extra ((2 : Fin 3).natAdd 7)).val=z.val.val
        rw [labelled,Fin.addCases_right]
        rfl
      have fromSource : G.Adj (labelled P Q apart extra (source.castAdd 3)).val
          (labelled P Q apart extra 9).val := by
        rw [labeledOld G P Q apart extra _ (by change source.val<7;exact source.isLt),zLabel]
        exact sourceEdge
      have sameRow : (labelled P Q apart extra (Odd35TriangleSixSecondTable11.row shift.h r)).val=
          (gapRows T shift.h.val (by omega) b.val c.val r).val := by
        have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
        rcases options with rfl|rfl|rfl|rfl
        · rfl
        · rfl
        · exact labeledOld G P Q apart extra _ (by change shift.h.val+1<7;omega)
        exact labeledOld G P Q apart extra _ (by change shift.h.val+2<7;omega)
      have fromRow : G.Adj (labelled P Q apart extra (Odd35TriangleSixSecondTable11.row shift.h r)).val
          (labelled P Q apart extra 9).val := by
        rw [sameRow,zLabel]
        exact edge
      exact Odd35TriangleSixCertificates11.realize G P Q apart extra once free noDetour (shift.close r) _ _
        (augmentedEdges G P Q apart extra _ _ _ (augmentedEdges G P Q apart extra _ _ _ known fromSource) fromRow)
        (fun _ _ _ h=>Bool.noConfusion h) (List.all_eq_true.mp routes r (List.mem_finRange _))
    have cap := losing available missed
    change available.card+13≤contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex (mid 1))+contacts Q (Q.vertex (mid 2)) at cap
    omega

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ)
    (stock : p+16≤2*δ) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  exact Odd35TriangleSixNoFans11.impossible G P Q apart minimum margin stock free standard detour
    (fun h fit ⟨fan⟩=>reject_fan G P Q apart minimum margin stock free standard detour ⟨h,by omega⟩ fan)

#print axioms extend
end Erdos556External.Odd35TriangleSixFinish11
