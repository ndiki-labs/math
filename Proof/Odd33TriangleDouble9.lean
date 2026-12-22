module
import all Odd33TriangleMask9
import all Odd33TriangleFanBudget9
import all Odd34TriangleFourRecruit10

namespace Erdos556External.Odd33TriangleDouble9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd34TriangleOrder10 (labelled)
open Odd33TriangleMask9 (labelQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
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

theorem charge_one {V : Type u} {q : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) (x : V) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) :
    contacts Q x≤(q+2)/2 := by
  classical
  let place (i : {i : Fin (q+1) // G.Adj x (Q.vertex i)}) : Fin ((q+2)/2) := ⟨i.val.val/2,by
    have := i.val.isLt
    omega⟩
  have distinct (i j : {i : Fin (q+1) // G.Adj x (Q.vertex i)})
      (next : i.val.val+1=j.val.val) : False := by
    let k : Fin q := ⟨i.val.val,by have := j.val.isLt;omega⟩
    have first : k.castSucc=i.val := Fin.ext rfl
    have last : k.succ=j.val := Fin.ext next
    have edge := Q.step k
    change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at edge
    rw [first,last] at edge
    exact free _ _ _ i.property j.property edge
  have once : Function.Injective place := by
    intro i j eq
    apply Subtype.ext
    apply Fin.ext
    have near : i.val.val/2=j.val.val/2 := congrArg Fin.val eq
    by_cases same : i.val.val=j.val.val
    · exact same
    by_cases earlier : i.val.val<j.val.val
    · exact False.elim (distinct i j (by omega))
    exact False.elim (distinct j i (by omega))
  simpa only [contacts,Fintype.card_fin] using Fintype.card_le_of_injective place once

private theorem augmentedEdges {V : Type u} {p q k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin k→Exterior P Q apart)
    (E : Odd34TriangleCertificates10.Edge (q+1+k)) (u v : Fin (q+1+k))
    (known : ∀ i j,E i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val)
    (edge : G.Adj (labelled P Q apart extra u).val (labelled P Q apart extra v).val) :
    ∀ i j,Odd34TriangleCertificates10.augment E u v i j=true →
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  intro i j data
  rcases Bool.or_eq_true_iff.mp data with old|new
  · exact known i j old
  rcases (of_decide_eq_true new : (i=u ∧ j=v) ∨ (i=v ∧ j=u)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  exact edge.symm

theorem reject_fan {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ)
    (stock : p+17≤2*δ) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) (width : 3≤q ∧ q≤6) (h : Fin (q-2))
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h.val (by omega) r).val z.val.val) 2) :
    False := by
  classical
  let Z := Exterior P Q apart
  let T := liftOutside P Q apart
  let b := fan.vertices 0
  let c := fan.vertices 1
  let qAt (r : Fin 4) : Fin (q+1) := ⟨h.val+r.val,by omega⟩
  let a := Odd33TriangleMask9.mask G Q b.val.val
  let d := Odd33TriangleMask9.mask G Q c.val.val
  have hi (w : Z) := Odd33TriangleMask9.limit G Q w.val.val width
  have bit (w : Z) (i : Fin (q+1)) : (Odd33TriangleMask9.mask G Q w.val.val).testBit i.val=true ↔
      G.Adj w.val.val (Q.vertex i) := Odd33TriangleMask9.bit G Q w.val.val width i
  have counted (w : Z) : (Odd33TriangleDoubleTable9.shapeList q
      (Odd33TriangleMask9.mask G Q w.val.val)).length=contacts Q w.val.val :=
    Odd33TriangleMask9.count G Q w.val.val width
  have both (r : Fin 2) : G.Adj (fan.vertices r).val.val (Q.vertex (qAt fan.first)) ∧
      G.Adj (fan.vertices r).val.val (Q.vertex (qAt fan.last)) := ⟨(fan.starts r).symm,(fan.ends r).symm⟩
  have legal (r : Fin 2) :
      Odd33TriangleDoubleTable9.allowedShape q (Odd33TriangleMask9.mask G Q (fan.vertices r).val.val)=true := by
    unfold Odd33TriangleDoubleTable9.allowedShape
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact enough_members _ (q+1) _ _ (qAt fan.first).isLt (qAt fan.last).isLt
        (by have gap:=fan.gap; change h.val+fan.first.val≠h.val+fan.last.val;omega)
        ((bit (fan.vertices r) _).mpr (both r).1) ((bit (fan.vertices r) _).mpr (both r).2)
    apply List.all_eq_true.mpr
    intro i hi
    have bound := List.mem_range.mp hi
    have no : ¬((Odd33TriangleMask9.mask G Q (fan.vertices r).val.val).testBit i=true ∧
        (Odd33TriangleMask9.mask G Q (fan.vertices r).val.val).testBit (i+1)=true) := by
      rintro ⟨left,right⟩
      have x := (bit (fan.vertices r) ⟨i,by omega⟩).mp left
      have y := (bit (fan.vertices r) ⟨i+1,by omega⟩).mp right
      exact free _ _ _ x y (Q.step ⟨i,bound⟩)
    cases x : (Odd33TriangleMask9.mask G Q (fan.vertices r).val.val).testBit i <;>
      cases y : (Odd33TriangleMask9.mask G Q (fan.vertices r).val.val).testBit (i+1) <;>
        simp_all
  obtain ⟨lower,losing⟩ := Odd33TriangleFanBudget9.cover G minimum margin free P Q apart noStandard noDetour
    h.val (by omega) fan
  have centerAdj : G.Adj (Q.vertex (qAt 1)) (Q.vertex (qAt 2)) := Q.step ⟨h.val+1,by omega⟩
  have midpoint := Odd34TriangleFourRecruit10.pair_bound G free Q centerAdj
  change q+5≤contacts Q b.val.val+contacts Q c.val.val+
    contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at lower
  have total : 4≤(Odd33TriangleDoubleTable9.shapeList q a).length+
      (Odd33TriangleDoubleTable9.shapeList q d).length := by
    change 4≤(Odd33TriangleDoubleTable9.shapeList q (Odd33TriangleMask9.mask G Q b.val.val)).length+
      (Odd33TriangleDoubleTable9.shapeList q (Odd33TriangleMask9.mask G Q c.val.val)).length
    rw [counted b,counted c]
    omega
  have overlap : 2≤((List.range 4).filter (fun i=>Nat.testBit a (h.val+i) && Nat.testBit d (h.val+i))).length := by
    exact enough_members _ 4 _ _ fan.first.isLt fan.last.isLt (by have := fan.gap;omega)
      (Bool.and_eq_true_iff.mpr ⟨(bit b (qAt fan.first)).mpr (both 0).1,
        (bit c (qAt fan.first)).mpr (both 1).1⟩)
      (Bool.and_eq_true_iff.mpr ⟨(bit b (qAt fan.last)).mpr (both 0).2,
        (bit c (qAt fan.last)).mpr (both 1).2⟩)
  have checked := Odd33TriangleDoubleTable9.checked q a d h width (hi b) (hi c) (legal 0) (legal 1)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true total,decide_eq_true overlap⟩)
  have distinct : b≠c := fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
  let raw (source : Fin (q+1)) := (Finset.univ : Finset Z).filter (fun x=>G.Adj (Q.vertex source) x.val.val)
  let available (source : Fin (q+1)) := ((raw source).erase b).erase c
  have minRaw (source : Fin (q+1)) : 8≤(raw source).card+(q+2)/2 := by
    let s : Outside P := ⟨Q.vertex source,fun i=>apart i source⟩
    have toP := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex source) (fun i=>apart i source)
    have within := charge_one G Q (Q.vertex source) free
    have count := ShortWindowDetours.exterior_contacts G P Q apart s
    have sum := ShortWindowDetours.two_path_degree_split G P Q apart s
    change outsideContacts T s=Nat.card {z : Z // G.Adj (Q.vertex source) z.val.val} at count
    rw [Nat.card_eq_fintype_card] at count
    change degree G.Adj (Q.vertex source)=contacts P (Q.vertex source)+contacts Q (Q.vertex source)+
      outsideContacts T s at sum
    have rawCard : Fintype.card {z : Z // G.Adj (Q.vertex source) z.val.val}= (raw source).card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    have minDegree := minimum (Q.vertex source)
    omega
  have outsideCharge (source : Fin (q+1)) : (raw source).card≤(available source).card+
      (if G.Adj (Q.vertex source) b.val.val then 1 else 0)+
      (if G.Adj (Q.vertex source) c.val.val then 1 else 0) := by
    by_cases hb : G.Adj (Q.vertex source) b.val.val
    · have bIn : b∈raw source := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
      by_cases hc : G.Adj (Q.vertex source) c.val.val
      · have cIn : c∈(raw source).erase b := Finset.mem_erase.mpr ⟨Ne.symm distinct,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
        simp only [hb,hc,ite_true,available,Finset.card_erase_of_mem bIn,Finset.card_erase_of_mem cIn]
        omega
      have cOut : c∉(raw source).erase b := fun mem=>hc (Finset.mem_filter.mp (Finset.mem_erase.mp mem).2).2
      simp only [available,Finset.erase_eq_of_notMem cOut,Finset.card_erase_of_mem bIn,if_pos hb,if_neg hc]
      omega
    have bOut : b∉raw source := fun mem=>hb (Finset.mem_filter.mp mem).2
    by_cases hc : G.Adj (Q.vertex source) c.val.val
    · have cIn : c∈raw source := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
      simp only [available,Finset.erase_eq_of_notMem bOut,Finset.card_erase_of_mem cIn,if_neg hb,if_pos hc]
      omega
    have cOut : c∉raw source := fun mem=>hc (Finset.mem_filter.mp mem).2
    simp [available,Finset.erase_eq_of_notMem bOut,Finset.erase_eq_of_notMem cOut,hb,hc]
  have adjBit (source : Fin (q+1)) (w : Z) :
      ((Odd33TriangleMask9.mask G Q w.val.val).testBit source.val=true) ↔
        G.Adj (Q.vertex source) w.val.val := (bit w source).trans (G.adj_comm _ _)
  let labelExtra (z : Z) (i : Fin 3) : Z := if i=0 then b else if i=1 then c else z
  have onceExtra (z : Z) (zb : z≠b) (zc : z≠c) : Function.Injective (labelExtra z) := by
    intro i j eq
    have options (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases options i with rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl <;>
      simp_all [labelExtra,Ne.symm distinct,Ne.symm zb,Ne.symm zc]
  have zLabel (z : Z) :
      (labelled P Q apart (labelExtra z) (Odd33TriangleDoubleTable9.extraLabel q)).val=z.val.val := by
    change (labelled P Q apart (labelExtra z) ((2 : Fin 3).natAdd (q+1))).val=z.val.val
    rw [labelled,Fin.addCases_right]
    rfl
  have sourceLink (source : Fin (q+1)) (z : Z) (edge : G.Adj (Q.vertex source) z.val.val) :
      G.Adj (labelled P Q apart (labelExtra z) (source.castAdd 3)).val
        (labelled P Q apart (labelExtra z) (Odd33TriangleDoubleTable9.extraLabel q)).val := by
    rw [labelQ G P Q apart (labelExtra z) _ (by change source.val<q+1;exact source.isLt),zLabel]
    exact edge
  have known (z : Z) := Odd33TriangleMask9.baseEdges G P Q apart (labelExtra z) (by decide) width b c
    (by simp [labelExtra]) (by simp [labelExtra])
  have missed (source : Fin (q+1)) (routes : Fin 4→Odd34TriangleCertificates10.Certificate q (q+1+3))
      (reaches : Odd33TriangleDoubleTable9.transferCheck q a d h source routes=true)
      (z : Z) (inAvailable : z∈available source) (r : Fin 4) :
      ¬G.Adj (gapRows T h.val (by omega) b.val c.val r).val z.val.val := by
    intro edge
    obtain ⟨zc,hz⟩ := Finset.mem_erase.mp inAvailable
    obtain ⟨zb,zRaw⟩ := Finset.mem_erase.mp hz
    have fromSource := sourceLink source z (Finset.mem_filter.mp zRaw).2
    let extra := labelExtra z
    have sameRow : (labelled P Q apart extra (Odd33TriangleDoubleTable9.row h r)).val=
        (gapRows T h.val (by omega) b.val c.val r).val := by
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · change (labelled P Q apart extra ((0 : Fin 3).natAdd (q+1))).val=b.val.val
        rw [labelled,Fin.addCases_right]
        rfl
      · change (labelled P Q apart extra ((1 : Fin 3).natAdd (q+1))).val=c.val.val
        rw [labelled,Fin.addCases_right]
        rfl
      · exact labelQ G P Q apart extra _ (by change h.val+1<q+1;omega)
      exact labelQ G P Q apart extra _ (by change h.val+2<q+1;omega)
    have fromRow : G.Adj (labelled P Q apart extra (Odd33TriangleDoubleTable9.row h r)).val
        (labelled P Q apart extra (Odd33TriangleDoubleTable9.extraLabel q)).val := by
      rw [sameRow,zLabel]
      exact edge
    exact Odd34TriangleCertificates10.realize G P Q apart extra (onceExtra z zb zc) free noDetour (routes r) _
      (augmentedEdges G P Q apart extra _ _ _ (augmentedEdges G P Q apart extra _ _ _ (known z) fromSource) fromRow)
      (List.all_eq_true.mp reaches r (List.mem_finRange _))
  cases picked : Odd33TriangleDoubleTable9.data q a d h.val with
  | impossible cert =>
    let extra (j : Fin 2) : Z := if j=0 then b else c
    have once : Function.Injective extra := by
      intro i j equal
      have opts (k : Fin 2) : k=0∨k=1 := by omega
      rcases opts i with rfl|rfl <;> rcases opts j with rfl|rfl <;>
        simp_all [extra,Ne.symm distinct]
    have stepMatch := Odd33TriangleMask9.baseEdges G P Q apart extra (by decide)
      width b c (by simp [extra]) (by simp [extra])
    have finish : Odd34TriangleCertificates10.check (n:=2)
        (Odd33TriangleDoubleTable9.base q a d) cert=true := by
      simpa only [Odd33TriangleDoubleTable9.verified,picked] using checked
    exact Odd34TriangleCertificates10.realize G P Q apart extra once free noDetour cert _ stepMatch finish
  | transfer source routes =>
    have chosen := checked
    rw [Odd33TriangleDoubleTable9.verified,picked] at chosen
    obtain ⟨charged,reaches⟩ := Bool.and_eq_true_iff.mp chosen
    have charge : Odd33TriangleDoubleTable9.cost q a d source≤11 := of_decide_eq_true charged
    have realCharge : (q+2)/2+contacts Q b.val.val+contacts Q c.val.val+
        (if G.Adj (Q.vertex source) b.val.val then 1 else 0)+
        (if G.Adj (Q.vertex source) c.val.val then 1 else 0)≤11 := by
      unfold Odd33TriangleDoubleTable9.cost at charge
      change (q+2)/2+(Odd33TriangleDoubleTable9.shapeList q (Odd33TriangleMask9.mask G Q b.val.val)).length+
        (Odd33TriangleDoubleTable9.shapeList q (Odd33TriangleMask9.mask G Q c.val.val)).length+
        (if (Odd33TriangleMask9.mask G Q b.val.val).testBit source.val then 1 else 0)+
        (if (Odd33TriangleMask9.mask G Q c.val.val).testBit source.val then 1 else 0)≤11 at charge
      simp only [counted b,counted c,adjBit source b,adjBit source c] at charge
      exact charge
    have cap := losing (available source) (missed source routes reaches)
    change (available source).card+(q+5)≤contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at cap
    have enough := minRaw source
    have gone := outsideCharge source
    omega
  | endFans =>
    have yes := checked
    rw [Odd33TriangleDoubleTable9.verified,picked] at yes
    obtain ⟨fixed,bitA,bitD⟩ := (of_decide_eq_true yes : q=3 ∧ a=9 ∧ d=9)
    have b0 : G.Adj b.val.val (Q.vertex 0) := (bit b 0).mp (by
      change a.testBit (0 : Fin (q+1)).val=true
      rw [bitA,show (0 : Fin (q+1)).val=0 by rfl]
      decide)
    have c0 : G.Adj c.val.val (Q.vertex 0) := (bit c 0).mp (by
      change d.testBit (0 : Fin (q+1)).val=true
      rw [bitD,show (0 : Fin (q+1)).val=0 by rfl]
      decide)
    have f0 : h.val=0 := by have := h.isLt;omega
    have noCenter (r : Fin 4) (one : r=1 ∨ r=2) :
        ¬G.Adj b.val.val (Q.vertex (qAt r)) := by
      intro edge
      have has := (bit b (qAt r)).mpr edge
      change a.testBit (h.val+r.val)=true at has
      rw [bitA,f0,Nat.zero_add] at has
      rcases one with rfl|rfl <;> contradiction
    let B := gapRows T h.val (by omega) b.val c.val
    have fails (z : Z) (member : z∈({b} : Finset Z)) (r : Fin 4) : ¬G.Adj (B r).val z.val.val := by
      have eq := Finset.mem_singleton.mp member
      subst z
      intro edge
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact G.irrefl edge
      · exact free _ _ _ c0.symm b0.symm edge
      · exact noCenter 1 (Or.inl rfl) edge.symm
      exact noCenter 2 (Or.inr rfl) edge.symm
    have cap := losing {b} fails
    change ({b} : Finset Z).card+(q+5)≤contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at cap
    rw [Finset.card_singleton] at cap
    have degreeB := charge_one G Q b.val.val free
    have degreeC := charge_one G Q c.val.val free
    omega
  | fullFans left right leftClose rightClose common =>
    have yes := checked
    rw [Odd33TriangleDoubleTable9.verified,picked] at yes
    simp only [Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨fixed,⟨⟨⟨aLeft,dLeft⟩,aRight⟩,dRight⟩⟩,leftWorks⟩,rightWorks⟩,commonWorks⟩ := yes
    have allAvailable (source : Fin (q+1)) (noB : a.testBit source.val=false) (noC : d.testBit source.val=false) :
        available source=raw source := by
      have bFar : b∉raw source := by
        intro member
        have bit := (adjBit source b).mpr (Finset.mem_filter.mp member).2
        change a.testBit source.val=true at bit
        rw [noB] at bit
        contradiction
      have cFar : c∉raw source := by
        intro member
        have bit := (adjBit source c).mpr (Finset.mem_filter.mp member).2
        change d.testBit source.val=true at bit
        rw [noC] at bit
        contradiction
      simp [available,Finset.erase_eq_of_notMem bFar,Finset.erase_eq_of_notMem cFar]
    have leftAll := allAvailable left aLeft dLeft
    have rightAll := allAvailable right aRight dRight
    let U := raw left∪raw right
    have allMissed (z : Z) (hz : z∈U) (r : Fin 4) :
        ¬G.Adj (gapRows T h.val (by omega) b.val c.val r).val z.val.val := by
      rcases Finset.mem_union.mp hz with hl|hr
      · exact missed left leftClose leftWorks z (by rwa [leftAll]) r
      exact missed right rightClose rightWorks z (by rwa [rightAll]) r
    have cap := losing U allMissed
    change U.card+(q+5)≤contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at cap
    have sizeL := minRaw left
    have sizeR := minRaw right
    have degreeB := charge_one G Q b.val.val free
    have degreeC := charge_one G Q c.val.val free
    have maxU : U.card≤4 := by omega
    have same : raw right=U := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    obtain ⟨z,hl⟩ := Finset.card_pos.mp (by omega : 0<(raw left).card)
    have hr : z∈raw right := by rw [same];exact Finset.mem_union_left _ hl
    have membership : z∈available left := by rwa [leftAll]
    obtain ⟨zc,hz⟩ := Finset.mem_erase.mp membership
    obtain ⟨zb,_⟩ := Finset.mem_erase.mp hz
    have edgeL := sourceLink left z (Finset.mem_filter.mp hl).2
    have edgeR := sourceLink right z (Finset.mem_filter.mp hr).2
    exact Odd34TriangleCertificates10.realize G P Q apart (labelExtra z) (onceExtra z zb zc) free noDetour common _
      (augmentedEdges G P Q apart (labelExtra z) _ _ _
        (augmentedEdges G P Q apart (labelExtra z) _ _ _ (known z) edgeL) edgeR) commonWorks

#check reject_fan
#print axioms reject_fan
end Erdos556External.Odd33TriangleDouble9
