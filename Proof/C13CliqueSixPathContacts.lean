module
import all C13CliqueSixLongRows
import all C13CliqueSixLongGeometry

/-! Christian Hissibini, private. Bound the number of first
attachments along a shortest long return according to its marked ends. -/
namespace Erdos556External.C13CliqueSixPathContacts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSixLongRows C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def ends (M : Shortest G f 6) : Nat :=
  (if 2 ≤ (attachments G f M.route.x).card then 1 else 0)+
  (if 2 ≤ (attachments G f M.route.y).card then 1 else 0)

theorem end_count (M : Shortest G f 6) : ends M ≤ 2 := by
  unfold ends
  split <;> split <;> decide

theorem marked_ends (M : Shortest G f 6) (long : 11 ≤ M.length) :
    ((pathSet M).filter (fun x=>2 ≤ (attachments G f x).card)).card ≤ ends M := by
  classical
  let p := M.length
  let left := M.route.x
  let right := M.route.y
  let both : Finset (Fin n) := {left,right}
  let attached := (pathSet M).filter (fun x=>2 ≤ (attachments G f x).card)
  have sub : attached⊆both.filter (fun x=>2 ≤ (attachments G f x).card) := by
    intro z hz
    obtain ⟨touch,many⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,rfl⟩ := (in_path M z).mp touch
    refine Finset.mem_filter.mpr ⟨?_,many⟩
    simp only [both,Finset.mem_insert,Finset.mem_singleton,left,right]
    by_cases early : i.val=0
    · rw [show i=0 from Fin.ext early]
      exact Or.inl M.route.path.first
    by_cases late : i.val=M.length
    · rw [show i=Fin.last M.length from Fin.ext late]
      exact Or.inr M.route.path.last
    have top := i.isLt
    exact (C13CliqueSixLongGeometry.no_internal_multiple M long i (by omega) (by omega) many).elim
  have cap := Finset.card_le_card sub
  have neq : left≠right := by
    intro eq
    have pathEq := M.route.path.first.trans (eq.trans M.route.path.last.symm)
    have val := congrArg Fin.val (M.route.path.injective pathEq)
    change 0=M.length at val
    omega
  have count : (both.filter (fun x=>2 ≤ (attachments G f x).card)).card=ends M := by
    let test (v : Fin n) := 2 ≤ (attachments G f v).card
    have one : ({right} : Finset (Fin n)).filter test=(if test right then {right} else ∅) := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_singleton]
      split <;> simp_all
    have diff : M.route.x≠M.route.y := neq
    change ((insert left {right} : Finset (Fin n)).filter test).card=ends M
    rw [Finset.filter_insert,one]
    unfold test left right ends
    by_cases a : 2 ≤ (attachments G f M.route.x).card <;>
      by_cases b : 2 ≤ (attachments G f M.route.y).card <;>
      simp [a,b,diff,Finset.card_pair]
  exact cap.trans_eq count

private theorem too_far_from_left (M : Shortest G f 6) (i : Fin (M.length+1))
    (away : 6 ≤ i.val) (before : i.val < M.length)
    (mark : 2 ≤ (attachments G f M.route.x).card)
    (touch : 0 < (attachments G f (M.route.path.vertex i)).card) : False := by
  obtain ⟨a,b,ne,edgeA,edgeB⟩ := distinct_labels mark touch
  let P := M.route.path
  let Q := segment P 0 i (Nat.zero_le _)
  let actual : (relation G).SimplePath i.val M.route.x (P.vertex i) := Q.path.reframe P.first rfl
  have clean (j : Fin (i.val+1)) : actual.vertex j∉Set.range f := by
    have h : actual.vertex j∈Interval P 0 i := Q.contained j
    obtain ⟨k,_,_,eq⟩ := h
    exact eq ▸ M.route.exterior k
  have lower := M.minimal i.val away ⟨M.route.x,P.vertex i,a,b,ne,edgeA,edgeB,actual,clean⟩
  omega

private theorem too_far_from_right (M : Shortest G f 6) (i : Fin (M.length+1))
    (away : 6 ≤ M.length-i.val) (after : 0 < i.val)
    (mark : 2 ≤ (attachments G f M.route.y).card)
    (touch : 0 < (attachments G f (M.route.path.vertex i)).card) : False := by
  obtain ⟨b,a,ne,edgeB,edgeA⟩ := distinct_labels mark touch
  let P := M.route.path
  let Q := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let actual : (relation G).SimplePath (M.length-i.val) (P.vertex i) M.route.y :=
    Q.path.reframe rfl P.last
  have clean (j : Fin (M.length-i.val+1)) : actual.vertex j∉Set.range f := by
    have h : actual.vertex j∈Interval P i (Fin.last M.length) := Q.contained j
    obtain ⟨k,_,_,eq⟩ := h
    exact eq ▸ M.route.exterior k
  have lower := M.minimal _ away ⟨P.vertex i,M.route.y,a,b,ne.symm,edgeA,edgeB,actual,clean⟩
  omega

private theorem attach_right {M : Shortest G f 6} (i : Fin (M.length+1))
    (after : 0 < i.val) (far : 6 ≤ M.length-i.val) {a : Fin 6}
    (edge : G.adj (labels M i) (f a)=true) : a=M.route.b := by
  by_contra ne
  let P := M.route.path
  let Q := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let actual : (relation G).SimplePath (M.length-i.val) (P.vertex i) M.route.y :=
    Q.path.reframe rfl P.last
  have clean (j : Fin (M.length-i.val+1)) : actual.vertex j∉Set.range f := by
    have h : actual.vertex j∈Interval P i (Fin.last M.length) := Q.contained j
    obtain ⟨k,_,_,ek⟩ := h
    exact ek ▸ M.route.exterior k
  have bound := M.minimal _ far ⟨P.vertex i,M.route.y,a,M.route.b,ne,edge,M.route.last,actual,clean⟩
  omega

private theorem attach_left {M : Shortest G f 6} (i : Fin (M.length+1))
    (before : i.val < M.length) (far : 6 ≤ i.val) {b : Fin 6}
    (edge : G.adj (labels M i) (f b)=true) : b=M.route.a := by
  by_contra ne
  let P := M.route.path
  let Q := segment P 0 i (Nat.zero_le _)
  let actual : (relation G).SimplePath i.val M.route.x (P.vertex i) := Q.path.reframe P.first rfl
  have clean (j : Fin (i.val+1)) : actual.vertex j∉Set.range f := by
    have h : actual.vertex j∈Interval P 0 i := Q.contained j
    obtain ⟨k,_,_,ek⟩ := h
    exact ek ▸ M.route.exterior k
  have bound := M.minimal _ far ⟨M.route.x,P.vertex i,M.route.a,b,Ne.symm ne,M.route.first,edge,actual,clean⟩
  omega

private theorem spanning {M : Shortest G f 6} (lo hi : Fin (M.length+1))
    (a : 0 < lo.val) (b : hi.val < M.length) (gap : 6 ≤ hi.val-lo.val)
    (left : G.adj (labels M lo) (f M.route.b)=true)
    (right : G.adj (labels M hi) (f M.route.a)=true) : False := by
  let P := M.route.path
  let part := segment P lo hi (by omega)
  have clean (j : Fin (hi.val-lo.val+1)) : part.path.vertex j∉Set.range f := by
    obtain ⟨k,_,_,eq⟩ := part.contained j
    exact eq ▸ M.route.exterior k
  have short := M.minimal _ gap ⟨P.vertex lo,P.vertex hi,M.route.b,M.route.a,
    M.route.distinct.symm,left,right,part.path,clean⟩
  omega

theorem paid (M : Shortest G f 6) (long : 11 ≤ M.length) :
    ((pathSet M).filter (fun x=>0 < (attachments G f x).card)).card≤
      if ends M=2 then 2 else if ends M=1 then 7 else 8 := by
  classical
  let e := labels M
  let U := (Finset.univ : Finset (Fin (M.length+1))).filter
    (fun i=>0 < (attachments G f (e i)).card)
  have order : (pathSet M).filter (fun x=>0 < (attachments G f x).card)=U.map e := by
    ext x
    simp [pathSet,U,e,Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  rw [order,Finset.card_map]
  let p := M.length
  let L := U.filter (fun i=>0 < i.val ∧ i.val ≤ 5)
  let H := U.filter (fun i=>p-5 ≤ i.val ∧ i.val < p)
  have contact (i : Fin (p+1)) (hi : i∈U) :
      0 < (attachments G f (M.route.path.vertex i)).card := (Finset.mem_filter.mp hi).2
  have image_bound (Q : Finset (Fin (p+1))) (I : Finset Nat) (ok : ∀ i∈Q,i.val∈I) :
      Q.card ≤ I.card := by
    have sub : Q.image Fin.val⊆I := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact ok i hi
    have cap := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ Fin.val_injective] at cap
  have twoMark : ends M=2 → 2 ≤ (attachments G f M.route.x).card ∧
      2 ≤ (attachments G f M.route.y).card := by
    unfold ends
    split <;> split <;> omega
  split
  · rename_i both
    have rep := twoMark both
    have allowed (i : Fin (p+1)) (hi : i∈U) : i.val=0 ∨ i.val=p := by
      by_contra! bad
      have top := i.isLt
      have atI := contact i hi
      by_cases left : 6 ≤ i.val
      · exact too_far_from_left M i left (by omega) rep.1 atI
      exact too_far_from_right M i (by omega) (by omega) rep.2 atI
    have cap := image_bound U ({0,p} : Finset Nat) (by intro i hi;simpa using allowed i hi)
    exact cap.trans ((Finset.card_insert_le _ _).trans (by simp))
  split
  · rename_i one
    have valid : 2≤(attachments G f M.route.x).card ∨ 2≤(attachments G f M.route.y).card := by
      unfold ends at one
      split at one <;> split at one <;> omega
    rcases valid with m|m
    · have allowed (i : Fin (p+1)) (hi : i∈U) : i.val∈insert p (Finset.Icc 0 5) := by
        have top := i.isLt
        by_cases endAt : i.val=p
        · exact Finset.mem_insert.mpr (Or.inl endAt)
        have bound : i.val ≤ 5 := by
          by_contra! far
          exact too_far_from_left M i (by omega) (by omega) m (contact i hi)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨Nat.zero_le _,bound⟩))
      exact (image_bound U _ allowed).trans ((Finset.card_insert_le _ _).trans (by decide +kernel))
    have allowed (i : Fin (p+1)) (hi : i∈U) : i.val∈insert 0 (Finset.Icc (p-5) p) := by
      have top := i.isLt
      by_cases startAt : i.val=0
      · exact Finset.mem_insert.mpr (Or.inl startAt)
      have bound : p-5 ≤ i.val := by
        by_contra! far
        exact too_far_from_right M i (by omega) (by omega) m (contact i hi)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨bound,by omega⟩))
    exact (image_bound U _ allowed).trans ((Finset.card_insert_le _ _).trans (by rw [Nat.card_Icc];omega))
  let E : Finset (Fin (p+1)) := {0,Fin.last p}
  have inclusion : U⊆E∪L∪H := by
    intro i hi
    have fit := i.isLt
    have atI := contact i hi
    by_cases endpoint : i.val=0 ∨ i.val=p
    · have e : i∈E := by
        rcases endpoint with e|e
        · have eq : i=0 := Fin.ext e
          simp [E,eq]
        have eq : i=Fin.last p := Fin.ext e
        simp [E,eq]
      simp [e]
    have edge : i.val ≤ 5 ∨ p-5 ≤ i.val := by
      by_contra! impossible
      have absent := no_attachment M i (by omega) (by omega) (by omega)
      omega
    rcases edge with left|right
    · have hp : i∈L := Finset.mem_filter.mpr ⟨hi,by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    have hp : i∈H := Finset.mem_filter.mpr ⟨hi,by omega⟩
    exact Finset.mem_union_right _ hp
  have pair := Finset.card_insert_le (0 : Fin (p+1)) ({Fin.last p} : Finset (Fin (p+1)))
  have atEnds : E.card ≤ 2 := by simpa [E] using pair
  have extParts := (Finset.card_le_card inclusion).trans (Finset.card_union_le _ _)
  have addParts := Finset.card_union_le E L
  have fitL (i : Fin (p+1)) (hi : i∈L) : 1 ≤ i.val ∧ i.val ≤ 5 := (Finset.mem_filter.mp hi).2
  have fitH (i : Fin (p+1)) (hi : i∈H) : p-5 ≤ i.val ∧ i.val ≤ p-1 := by
    obtain ⟨_,fits⟩ := Finset.mem_filter.mp hi
    omega
  have anywhereL : L.card ≤ 5 :=
    (image_bound L (Finset.Icc 1 5) (fun i hi=>Finset.mem_Icc.mpr (fitL i hi))).trans (by decide +kernel)
  have anywhereH : H.card ≤ 5 :=
    (image_bound H (Finset.Icc (p-5) (p-1)) (fun i hi=>Finset.mem_Icc.mpr (fitH i hi))).trans
      (by rw [Nat.card_Icc];omega)
  by_cases leftGone : L=∅
  · simp [leftGone] at extParts
    omega
  by_cases rightGone : H=∅
  · simp [rightGone] at extParts
    omega
  have close (i : Fin (p+1)) (hi : i∈L) (j : Fin (p+1)) (hj : j∈H) : j.val-i.val ≤ 5 := by
    have hl := fitL i hi
    have hr := fitH j hj
    have iU := Finset.mem_of_mem_filter _ hi
    have jU := Finset.mem_of_mem_filter _ hj
    obtain ⟨a,ai⟩ := Finset.card_pos.mp (contact i iU)
    obtain ⟨b,bj⟩ := Finset.card_pos.mp (contact j jU)
    have eqA := attach_right i (by omega) (by omega) (attached ai)
    have eqB := attach_left j (by omega) (by omega) (attached bj)
    have ai := attached ai
    have bj := attached bj
    rw [eqA] at ai
    rw [eqB] at bj
    by_contra! tooBig
    exact spanning i j (by omega) (by omega) tooBig ai bj
  let a := L.min' (Finset.nonempty_iff_ne_empty.mpr leftGone)
  let b := H.max' (Finset.nonempty_iff_ne_empty.mpr rightGone)
  have aMem : a∈L := Finset.min'_mem _ _
  have bMem : b∈H := Finset.max'_mem _ _
  have range (i : Fin (p+1)) (hi : i∈L∪H) : i.val∈Finset.Icc a.val b.val := by
    have aFit := fitL a aMem
    have bFit := fitH b bMem
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hi with h|h
    · have min := Finset.min'_le L i h
      change a.val ≤ i.val at min
      have fit := fitL i h
      omega
    have top := Finset.le_max' H i h
    change i.val ≤ b.val at top
    have fit := fitH i h
    omega
  have width := close a aMem b bMem
  have parts := (image_bound (L∪H) _ range).trans (show (Finset.Icc a.val b.val).card≤6 by
    rw [Nat.card_Icc]
    omega)
  rw [Finset.union_assoc] at inclusion
  exact (Finset.card_le_card inclusion).trans ((Finset.card_union_le _ _).trans (by omega))

#print axioms marked_ends
#print axioms paid
end Erdos556External.C13CliqueSixPathContacts
