module
import all Odd33TriangleDoubleTable9

namespace Erdos556External.Odd33TriangleMask9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd34TriangleOrder10 (labelled)
open Odd33TriangleDoubleTable9 (base path oneFan)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

def encode {q : Nat} (f : Fin (q+1)→Bool) : Nat :=
  ((List.finRange (q+1)).map fun k=>if f k then 2^k.val else 0).sum

theorem encode_valid {q : Nat} (width : 3≤q ∧ q≤6) (f : Fin (q+1)→Bool) :
    encode f<2^(q+1) ∧ ∀ i : Fin (q+1),(encode f).testBit i.val=f i := by
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · have check : ∀ g : Fin 4→Bool,encode (q:=3) g<16 ∧ ∀ i : Fin 4,(encode (q:=3) g).testBit i.val=g i := by
      decide +kernel
    exact check f
  · have check : ∀ g : Fin 5→Bool,encode (q:=4) g<32 ∧ ∀ i : Fin 5,(encode (q:=4) g).testBit i.val=g i := by
      decide +kernel
    exact check f
  · have check : ∀ g : Fin 6→Bool,encode (q:=5) g<64 ∧ ∀ i : Fin 6,(encode (q:=5) g).testBit i.val=g i := by
      decide +kernel
    exact check f
  have check : ∀ g : Fin 7→Bool,encode (q:=6) g<128 ∧ ∀ i : Fin 7,(encode (q:=6) g).testBit i.val=g i := by
    decide +kernel
  exact check f

noncomputable def mask {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1)) (x : V) : Nat :=
  encode (fun i=>decide (G.Adj x (Q.vertex i)))

theorem limit {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1)) (x : V) (w : 3≤q ∧ q≤6) : mask G Q x<2^(q+1) :=
  (encode_valid w _).1

theorem bit {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1)) (x : V) (w : 3≤q ∧ q≤6) (i : Fin (q+1)) :
    (mask G Q x).testBit i.val=true ↔ G.Adj x (Q.vertex i) := by
  unfold mask
  rw [(encode_valid w _).2 i]
  exact Iff.of_eq decide_eq_true_eq

theorem count {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1)) (x : V) (w : 3≤q ∧ q≤6) :
    (Odd33TriangleDoubleTable9.shapeList q (mask G Q x)).length=contacts Q x := by
  classical
  let M := mask G Q x
  let S : Finset (Fin (q+1)) := Finset.univ.filter (fun i=>G.Adj x (Q.vertex i))
  let U : Finset Nat := (Odd33TriangleDoubleTable9.shapeList q M).toFinset
  have matchSet : S.image Fin.val=U := by
    ext z
    simp only [S,U,Odd33TriangleDoubleTable9.shapeList,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,List.mem_toFinset,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨i,yes,rfl⟩
      exact ⟨i.isLt,(bit G Q x w i).mpr yes⟩
    rintro ⟨lo,yes⟩
    exact ⟨⟨z,lo⟩,(bit G Q x w ⟨z,lo⟩).mp yes,rfl⟩
  have listNodup := (show (List.range (q+1)).Nodup from List.nodup_range).filter (Nat.testBit M)
  have cardU : U.card=(Odd33TriangleDoubleTable9.shapeList q M).length :=
    List.toFinset_card_of_nodup listNodup
  have cardS : S.card=contacts Q x := (Fintype.card_subtype _).symm
  rw [←cardU,←matchSet,Finset.card_image_of_injective _ Fin.val_injective,cardS]

theorem labelQ {V : Type u} {p q k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (extra : Fin k→Exterior P Q apart) (i : Fin (q+1+k)) (old : i.val<q+1) :
    (labelled P Q apart extra i).val=Q.vertex ⟨i.val,old⟩ := by
  have eq : i=(⟨i.val,old⟩ : Fin (q+1)).castAdd k := Fin.ext rfl
  calc
    _=(labelled P Q apart extra ((⟨i.val,old⟩ : Fin (q+1)).castAdd k)).val :=
      congrArg (fun j=>(labelled P Q apart extra j).val) eq
    _=Q.vertex ⟨i.val,old⟩ := by
      change ((Fin.addCases (liftOutside P Q apart).vertex (fun j=>(extra j).val)
        ((⟨i.val,old⟩ : Fin (q+1)).castAdd k)) : Outside P).val=Q.vertex ⟨i.val,old⟩
      rw [Fin.addCases_left]
      rfl

theorem baseEdges {V : Type u} {p q k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (extra : Fin k→Exterior P Q apart) (atLeast : 2≤k)
    (w : 3≤q ∧ q≤6) (b c : Exterior P Q apart) (actual0 : extra ⟨0,by omega⟩=b) (actual1 : extra ⟨1,by omega⟩=c) :
    ∀ i j,base q (mask G Q b.val.val) (mask G Q c.val.val) i j=true →
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  have oldStep (a b : Fin (q+1)) (next : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
    let u : Fin q := ⟨a.val,by omega⟩
    have first : u.castSucc=a := Fin.ext rfl
    have last : u.succ=b := Fin.ext next
    have link := Q.step u
    change G.Adj (Q.vertex u.castSucc) (Q.vertex u.succ) at link
    rwa [first,last] at link
  have rook (r : Fin k) (x : Exterior P Q apart) (named : extra r=x)
      (i j : Fin (q+1+k)) (single : oneFan q (mask G Q x.val.val) (q+1+r.val) i.val j.val=true) :
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
    have outside (i : Fin (q+1+k)) (eq : i.val=q+1+r.val) :
        (labelled P Q apart extra i).val=x.val.val := by
      have index : i=r.natAdd (q+1) := Fin.ext eq
      rw [index]
      simp [labelled,named]
    unfold oneFan at single
    rcases Bool.or_eq_true_iff.mp single with forward|backward
    · obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp forward
      obtain ⟨name,loc⟩ := (of_decide_eq_true p : i.val=q+1+r.val ∧ j.val<q+1)
      rw [outside i name,labelQ G P Q apart extra j loc]
      exact (bit G Q x.val.val w ⟨j.val,loc⟩).mp e
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp backward
    obtain ⟨name,loc⟩ := (of_decide_eq_true p : j.val=q+1+r.val ∧ i.val<q+1)
    rw [outside j name,labelQ G P Q apart extra i loc]
    exact ((bit G Q x.val.val w ⟨i.val,loc⟩).mp e).symm
  intro i j link
  unfold base at link
  rcases Bool.or_eq_true_iff.mp link with first|last
  · rcases Bool.or_eq_true_iff.mp first with step|firstFan
    · obtain ⟨oldI,oldJ,next⟩ : i.val<q+1 ∧ j.val<q+1 ∧ (i.val+1=j.val ∨ j.val+1=i.val) :=
        of_decide_eq_true step
      rw [labelQ G P Q apart extra i oldI,labelQ G P Q apart extra j oldJ]
      rcases next with forward|back
      · exact oldStep _ _ forward
      exact (oldStep _ _ back).symm
    exact rook ⟨0,by omega⟩ b actual0 i j firstFan
  exact rook ⟨1,by omega⟩ c actual1 i j last

end Erdos556External.Odd33TriangleMask9
