module
import all Odd34TriangleMask10
import all Odd34TriangleFanBudget10
import all Odd34TriangleFourRecruit10

namespace Erdos556External.Odd34TriangleDouble10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd34TriangleOrder10 (labelled)
open Odd34TriangleMask10 (labelQ)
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

private theorem charge_one {V : Type u} {q : Nat} (G : SimpleGraph V)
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
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : p+17≤2*δ) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) (width : q=5 ∨ q=6) (h : Fin (q-2))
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
  let a := Odd34TriangleMask10.mask G Q b.val.val
  let d := Odd34TriangleMask10.mask G Q c.val.val
  have hi (w : Z) := Odd34TriangleMask10.limit G Q w.val.val width
  have bit (w : Z) (i : Fin (q+1)) : (Odd34TriangleMask10.mask G Q w.val.val).testBit i.val=true ↔
      G.Adj w.val.val (Q.vertex i) := Odd34TriangleMask10.bit G Q w.val.val width i
  have counted (w : Z) : (Odd34TriangleDoubleTable10.shapeList q
      (Odd34TriangleMask10.mask G Q w.val.val)).length=contacts Q w.val.val :=
    Odd34TriangleMask10.count G Q w.val.val width
  have both (r : Fin 2) : G.Adj (fan.vertices r).val.val (Q.vertex (qAt fan.first)) ∧
      G.Adj (fan.vertices r).val.val (Q.vertex (qAt fan.last)) := ⟨(fan.starts r).symm,(fan.ends r).symm⟩
  have legal (r : Fin 2) :
      Odd34TriangleDoubleTable10.allowedShape q (Odd34TriangleMask10.mask G Q (fan.vertices r).val.val)=true := by
    unfold Odd34TriangleDoubleTable10.allowedShape
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact enough_members _ (q+1) _ _ (qAt fan.first).isLt (qAt fan.last).isLt
        (by have gap:=fan.gap; change h.val+fan.first.val≠h.val+fan.last.val;omega)
        ((bit (fan.vertices r) _).mpr (both r).1) ((bit (fan.vertices r) _).mpr (both r).2)
    apply List.all_eq_true.mpr
    intro i hi
    have bound := List.mem_range.mp hi
    have no : ¬((Odd34TriangleMask10.mask G Q (fan.vertices r).val.val).testBit i=true ∧
        (Odd34TriangleMask10.mask G Q (fan.vertices r).val.val).testBit (i+1)=true) := by
      rintro ⟨left,right⟩
      have x := (bit (fan.vertices r) ⟨i,by omega⟩).mp left
      have y := (bit (fan.vertices r) ⟨i+1,by omega⟩).mp right
      exact free _ _ _ x y (Q.step ⟨i,bound⟩)
    cases x : (Odd34TriangleMask10.mask G Q (fan.vertices r).val.val).testBit i <;>
      cases y : (Odd34TriangleMask10.mask G Q (fan.vertices r).val.val).testBit (i+1) <;>
        simp_all
  obtain ⟨lower,losing⟩ := Odd34TriangleFanBudget10.cover G minimum margin free P Q apart noStandard noDetour
    h.val (by omega) fan
  have centerAdj : G.Adj (Q.vertex (qAt 1)) (Q.vertex (qAt 2)) := Q.step ⟨h.val+1,by omega⟩
  have midpoint := Odd34TriangleFourRecruit10.pair_bound G free Q centerAdj
  change q+6≤contacts Q b.val.val+contacts Q c.val.val+
    contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at lower
  have total : 5≤(Odd34TriangleDoubleTable10.shapeList q a).length+
      (Odd34TriangleDoubleTable10.shapeList q d).length := by
    change 5≤(Odd34TriangleDoubleTable10.shapeList q (Odd34TriangleMask10.mask G Q b.val.val)).length+
      (Odd34TriangleDoubleTable10.shapeList q (Odd34TriangleMask10.mask G Q c.val.val)).length
    rw [counted b,counted c]
    omega
  have overlap : 2≤((List.range 4).filter (fun i=>Nat.testBit a (h.val+i) && Nat.testBit d (h.val+i))).length := by
    exact enough_members _ 4 _ _ fan.first.isLt fan.last.isLt (by have := fan.gap;omega)
      (Bool.and_eq_true_iff.mpr ⟨(bit b (qAt fan.first)).mpr (both 0).1,
        (bit c (qAt fan.first)).mpr (both 1).1⟩)
      (Bool.and_eq_true_iff.mpr ⟨(bit b (qAt fan.last)).mpr (both 0).2,
        (bit c (qAt fan.last)).mpr (both 1).2⟩)
  have checked := Odd34TriangleDoubleTable10.checked q a d h width (hi b) (hi c) (legal 0) (legal 1)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true total,decide_eq_true overlap⟩)
  have distinct : b≠c := fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
  cases picked : Odd34TriangleDoubleTable10.data q a d h.val with
  | impossible cert =>
    let extra (j : Fin 2) : Z := if j=0 then b else c
    have once : Function.Injective extra := by
      intro i j equal
      have opts (k : Fin 2) : k=0∨k=1 := by omega
      rcases opts i with rfl|rfl <;> rcases opts j with rfl|rfl <;>
        simp_all [extra,Ne.symm distinct]
    have stepMatch := Odd34TriangleMask10.baseEdges G P Q apart extra (by decide)
      width b c (by simp [extra]) (by simp [extra])
    have finish : Odd34TriangleCertificates10.check (n:=2)
        (Odd34TriangleDoubleTable10.base q a d) cert=true := by
      simpa only [Odd34TriangleDoubleTable10.verified,picked] using checked
    exact Odd34TriangleCertificates10.realize G P Q apart extra once free noDetour cert _ stepMatch finish
  | transfer source routes =>
    have chosen := checked
    rw [Odd34TriangleDoubleTable10.verified,picked] at chosen
    obtain ⟨charged,reaches⟩ := Bool.and_eq_true_iff.mp chosen
    have charge : Odd34TriangleDoubleTable10.cost q a d source≤12 := of_decide_eq_true charged
    let raw := (Finset.univ : Finset Z).filter (fun x=>G.Adj (Q.vertex source) x.val.val)
    let available := (raw.erase b).erase c
    have minRaw : 8≤raw.card+(q+2)/2 := by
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
    have adjBit (w : Z) : ((Odd34TriangleMask10.mask G Q w.val.val).testBit source.val=true) ↔
        G.Adj (Q.vertex source) w.val.val := (bit w source).trans (G.adj_comm _ _)
    have realCharge : (q+2)/2+contacts Q b.val.val+contacts Q c.val.val+
        (if G.Adj (Q.vertex source) b.val.val then 1 else 0)+
        (if G.Adj (Q.vertex source) c.val.val then 1 else 0)≤12 := by
      unfold Odd34TriangleDoubleTable10.cost at charge
      change (q+2)/2+(Odd34TriangleDoubleTable10.shapeList q (Odd34TriangleMask10.mask G Q b.val.val)).length+
        (Odd34TriangleDoubleTable10.shapeList q (Odd34TriangleMask10.mask G Q c.val.val)).length+
        (if (Odd34TriangleMask10.mask G Q b.val.val).testBit source.val then 1 else 0)+
        (if (Odd34TriangleMask10.mask G Q c.val.val).testBit source.val then 1 else 0)≤12 at charge
      simp only [counted b,counted c,adjBit b,adjBit c] at charge
      exact charge
    have missed (z : Z) (inAvailable : z∈available) (r : Fin 4) :
        ¬G.Adj (gapRows T h.val (by omega) b.val c.val r).val z.val.val := by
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
      have known := Odd34TriangleMask10.baseEdges G P Q apart extra (by decide) width b c
        (by simp [extra]) (by simp [extra])
      have zLabel : (labelled P Q apart extra (Odd34TriangleDoubleTable10.extraLabel q)).val=z.val.val := by
        change (labelled P Q apart extra ((2 : Fin 3).natAdd (q+1))).val=z.val.val
        rw [labelled,Fin.addCases_right]
        rfl
      have fromSource : G.Adj (labelled P Q apart extra (source.castAdd 3)).val
          (labelled P Q apart extra (Odd34TriangleDoubleTable10.extraLabel q)).val := by
        rw [labelQ G P Q apart extra _ (by change source.val<q+1;exact source.isLt),zLabel]
        exact sourceEdge
      have sameRow : (labelled P Q apart extra (Odd34TriangleDoubleTable10.row h r)).val=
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
      have fromRow : G.Adj (labelled P Q apart extra (Odd34TriangleDoubleTable10.row h r)).val
          (labelled P Q apart extra (Odd34TriangleDoubleTable10.extraLabel q)).val := by
        rw [sameRow,zLabel]
        exact edge
      exact Odd34TriangleCertificates10.realize G P Q apart extra once free noDetour (routes r) _
        (augmentedEdges G P Q apart extra _ _ _ (augmentedEdges G P Q apart extra _ _ _ known fromSource) fromRow)
        (List.all_eq_true.mp reaches r (List.mem_finRange _))
    have cap := losing available missed
    change available.card+(q+6)≤contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex (qAt 1))+contacts Q (Q.vertex (qAt 2)) at cap
    omega

#check reject_fan
#print axioms reject_fan
end Erdos556External.Odd34TriangleDouble10
