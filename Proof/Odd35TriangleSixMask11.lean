module
import all Odd35TriangleSixSecondTable11

namespace Erdos556External.Odd35TriangleSixMask11
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35TriangleOrder11 (labelled)
open Odd35TriangleSixSecondTable11 (base path oneFan)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

def encode (f : Fin 7→Bool) : Nat :=
  ((List.finRange 7).map fun k=>if f k then 2^k.val else 0).sum

theorem encode_valid (f : Fin 7→Bool) : encode f<128 ∧ ∀ i : Fin 7,(encode f).testBit i.val=f i := by
  have check : ∀ g : Fin 7→Bool,encode g<128 ∧ ∀ i : Fin 7,(encode g).testBit i.val=g i := by
    decide +kernel
  exact check f

noncomputable def mask {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (x : V) : Nat :=
  encode (fun i=>decide (G.Adj x (Q.vertex i)))

theorem limit {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (x : V) : mask G Q x<128 :=
  (encode_valid _).1

theorem bit {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (x : V) (i : Fin 7) :
    (mask G Q x).testBit i.val=true ↔ G.Adj x (Q.vertex i) := by
  unfold mask
  rw [(encode_valid _).2 i]
  exact Iff.of_eq decide_eq_true_eq

theorem count {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (x : V) :
    (Odd35TriangleSixSecondTable11.shapeList (mask G Q x)).length=contacts Q x := by
  classical
  let M := mask G Q x
  let S : Finset (Fin 7) := Finset.univ.filter (fun i=>G.Adj x (Q.vertex i))
  let U : Finset Nat := (Odd35TriangleSixSecondTable11.shapeList M).toFinset
  have matchSet : S.image Fin.val=U := by
    ext z
    simp only [S,U,Odd35TriangleSixSecondTable11.shapeList,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,List.mem_toFinset,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨i,yes,rfl⟩
      exact ⟨i.isLt,(bit G Q x i).mpr yes⟩
    rintro ⟨lo,yes⟩
    exact ⟨⟨z,lo⟩,(bit G Q x ⟨z,lo⟩).mp yes,rfl⟩
  have listNodup := (show (List.range 7).Nodup from List.nodup_range).filter (Nat.testBit M)
  have cardU : U.card=(Odd35TriangleSixSecondTable11.shapeList M).length :=
    List.toFinset_card_of_nodup listNodup
  have cardS : S.card=contacts Q x := (Fintype.card_subtype _).symm
  rw [←cardU,←matchSet,Finset.card_image_of_injective _ Fin.val_injective,cardS]

private theorem labelQ {V : Type u} {p k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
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

theorem baseEdges {V : Type u} {p k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (extra : Fin k→Exterior P Q apart) (atLeast : 2≤k)
    (b c : Exterior P Q apart) (actual0 : extra ⟨0,by omega⟩=b) (actual1 : extra ⟨1,by omega⟩=c) :
    ∀ i j,base (mask G Q b.val.val) (mask G Q c.val.val) i j=true →
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  have oldStep (a b : Fin 7) (next : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
    let u : Fin 6 := ⟨a.val,by omega⟩
    have first : u.castSucc=a := Fin.ext rfl
    have last : u.succ=b := Fin.ext next
    have link := Q.step u
    change G.Adj (Q.vertex u.castSucc) (Q.vertex u.succ) at link
    rwa [first,last] at link
  have rook (r : Fin k) (x : Exterior P Q apart) (named : extra r=x)
      (i j : Fin (7+k)) (single : oneFan (mask G Q x.val.val) (7+r.val) i.val j.val=true) :
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
    have outside (i : Fin (7+k)) (eq : i.val=7+r.val) :
        (labelled P Q apart extra i).val=x.val.val := by
      have index : i=r.natAdd 7 := Fin.ext eq
      rw [index]
      simp [labelled,named]
    unfold oneFan at single
    rcases Bool.or_eq_true_iff.mp single with forward|backward
    · obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp forward
      obtain ⟨name,loc⟩ := (of_decide_eq_true p : i.val=7+r.val ∧ j.val<7)
      rw [outside i name,labelQ G P Q apart extra j loc]
      exact (bit G Q x.val.val ⟨j.val,loc⟩).mp e
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp backward
    obtain ⟨name,loc⟩ := (of_decide_eq_true p : j.val=7+r.val ∧ i.val<7)
    rw [outside j name,labelQ G P Q apart extra i loc]
    exact ((bit G Q x.val.val ⟨i.val,loc⟩).mp e).symm
  intro i j link
  unfold base at link
  rcases Bool.or_eq_true_iff.mp link with first|last
  · rcases Bool.or_eq_true_iff.mp first with step|firstFan
    · obtain ⟨oldI,oldJ,next⟩ : i.val<7 ∧ j.val<7 ∧ (i.val+1=j.val ∨ j.val+1=i.val) :=
        of_decide_eq_true step
      rw [labelQ G P Q apart extra i oldI,labelQ G P Q apart extra j oldJ]
      rcases next with forward|back
      · exact oldStep _ _ forward
      exact (oldStep _ _ back).symm
    exact rook ⟨0,by omega⟩ b actual0 i j firstFan
  exact rook ⟨1,by omega⟩ c actual1 i j last

end Erdos556External.Odd35TriangleSixMask11
