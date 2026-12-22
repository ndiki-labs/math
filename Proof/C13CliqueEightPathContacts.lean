module
import all C13CliqueEightLongRows
import all C13CliqueEightAttachmentCharge

/-! Christian Hissibini, private. Bound the number of first
attachments along a shortest long return according to its marked ends. -/
namespace Erdos556External.C13CliqueEightPathContacts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueEightLongRows C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 8 ↪ Fin n}

def ends (M : Shortest G f 4) : Nat :=
  (if 2 ≤ (attachments G f M.route.x).card then 1 else 0)+
  (if 2 ≤ (attachments G f M.route.y).card then 1 else 0)

theorem end_count (M : Shortest G f 4) : ends M ≤ 2 := by
  unfold ends
  split <;> split <;> decide

theorem marked_ends (M : Shortest G f 4) (long : 11 ≤ M.length) :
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
    exact (C13CliqueEightLongGeometry.no_internal_multiple M long i (by omega) (by omega) many).elim
  have cap := Finset.card_le_card sub
  have neq : left≠right := by
    intro eq
    have pathEq := M.route.path.first.trans (eq.trans M.route.path.last.symm)
    have val := congrArg Fin.val (M.route.path.injective pathEq)
    change 0=M.length at val
    omega
  have count : (both.filter (fun x=>2 ≤ (attachments G f x).card)).card=ends M := by
    let test (v : Fin n) := 2≤(attachments G f v).card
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

private theorem too_far_from_left (M : Shortest G f 4) (i : Fin (M.length+1))
    (away : 4 ≤ i.val) (before : i.val < M.length)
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

private theorem too_far_from_right (M : Shortest G f 4) (i : Fin (M.length+1))
    (away : 4 ≤ M.length-i.val) (after : 0 < i.val)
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

theorem paid (M : Shortest G f 4) (long : 11 ≤ M.length) :
    ((pathSet M).filter (fun x=>0 < (attachments G f x).card)).card ≤ 8-2*ends M := by
  classical
  let e := labels M
  let S := (Finset.univ : Finset (Fin (M.length+1))).filter
    (fun i=>0 < (attachments G f (e i)).card)
  have order : (pathSet M).filter (fun x=>0 < (attachments G f x).card)=S.map e := by
    ext x
    simp [pathSet,S,e,Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  rw [order,Finset.card_map]
  let q := M.length
  have qEq : q=M.length := rfl
  let markL := 2 ≤ (attachments G f M.route.x).card
  let markR := 2 ≤ (attachments G f M.route.y).card
  have permitted (i : Fin (q+1)) (hi : i∈S) :
      (i.val ≤ 3 ∨ q-3 ≤ i.val) ∧
      (markL → i.val ≤ 3 ∨ i.val=q) ∧ (markR → i.val=0 ∨ q-3 ≤ i.val) := by
    have top := i.isLt
    have actual : 0 < (attachments G f (M.route.path.vertex i)).card :=
      (Finset.mem_filter.mp hi).2
    refine ⟨?_,?_,?_⟩
    · by_contra! no
      have absent := no_attachment M i (by omega) (by omega) (by omega)
      omega
    · intro marked
      by_contra! no
      exact too_far_from_left M i (by omega) (by omega) marked actual
    intro marked
    by_contra! no
    exact too_far_from_right M i (by omega) (by omega) marked actual
  have charge (D : Finset Nat) (room : ∀ i∈S,i.val∈D) : S.card ≤ D.card := by
    have sub : S.image Fin.val⊆D := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact room _ hi
    have total := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ Fin.val_injective] at total
  have lower : (Finset.Icc 0 3).card=4 := by decide +kernel
  have upper : (Finset.Icc (q-3) q).card=4 := by rw [Nat.card_Icc];omega
  change S.card ≤ 8-2*((if markL then 1 else 0)+(if markR then 1 else 0))
  by_cases a : markL <;> by_cases b : markR
  · rw [if_pos a,if_pos b]
    have room := charge {0,q} (by
      intro i hi
      have h := permitted i hi
      have leftFit := h.2.1 a
      have rightFit := h.2.2 b
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega)
    have cap := Finset.card_insert_le 0 ({q} : Finset Nat)
    rw [Finset.card_singleton] at cap
    omega
  · rw [if_pos a,if_neg b]
    have room := charge (Finset.Icc 0 3∪{q}) (by
      intro i hi
      have sub := (permitted i hi).2.1 a
      simpa [or_comm] using sub)
    have cap := Finset.card_union_le (Finset.Icc 0 3) ({q} : Finset Nat)
    rw [lower,Finset.card_singleton] at cap
    omega
  · rw [if_neg a,if_pos b]
    have room := charge ({0}∪Finset.Icc (q-3) q) (by
      intro i hi
      have sub := (permitted i hi).2.2 b
      have fits := i.isLt
      simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_Icc]
      omega)
    have cap := Finset.card_union_le ({0} : Finset Nat) (Finset.Icc (q-3) q)
    rw [upper,Finset.card_singleton] at cap
    omega
  rw [if_neg a,if_neg b]
  have room := charge (Finset.Icc 0 3∪Finset.Icc (q-3) q) (by
    intro i hi
    have sub := (permitted i hi).1
    have fits := i.isLt
    simp only [Finset.mem_union,Finset.mem_Icc]
    omega)
  have cap := Finset.card_union_le (Finset.Icc 0 3) (Finset.Icc (q-3) q)
  rw [lower,upper] at cap
  omega

#print axioms marked_ends
#print axioms paid
end Erdos556External.C13CliqueEightPathContacts
