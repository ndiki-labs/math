module
public meta import Lean.PrivateName
import all C13CliqueSevenHighAnchors
import all C13BrandtBalancedRemainder

/-! Christian Hissibini, private. Short prescribed paths in a physical
cut from a common-neighbor budget. Every intermediate vertex is
chosen inside the specified two shores. -/
namespace Erdos556External.C13SixDenseCutPaths

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "denseRoot%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtBalancedRemainder
    `Erdos556External.C13BrandtBalancedRemainder.rooted_subset))

private theorem endpoints {n r : Nat} (S : Finset (Fin n)) (nonzero : 0<r)
    (room : r+1≤S.card) {x y : Fin n} (hx : x∈S) (hy : y∈S) (ne : x≠y) :
    ∃ w : Fin (r+1) ↪ Fin n,w 0=x ∧ w (Fin.last r)=y ∧ (∀ i,w i∈S) := by
  classical
  let T := S.erase y
  have tSize : T.card+1=S.card := Finset.card_erase_add_one hy
  obtain ⟨v,start,elts⟩ := (denseRoot%) T x (Finset.mem_erase.mpr ⟨ne,hx⟩)
    (show r-1+1≤T.card by omega)
  let a := (finCongr (show r=r-1+1 by omega)).toEmbedding.trans v
  let w : Fin (r+1) ↪ Fin n :=
    ⟨Fin.lastCases y a,by
      intro i j eq
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · rename_i j
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at eq
        exact ((Finset.mem_erase.mp (elts _)).1 (show a j=y from eq.symm)).elim
      · rename_i i
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at eq
        exact ((Finset.mem_erase.mp (elts _)).1 (show a i=y from eq)).elim
      rename_i i j
      simp only [Fin.lastCases_castSucc] at eq
      exact congrArg Fin.castSucc (a.injective eq)⟩
  refine ⟨w,?_,?_,?_⟩
  · let zero : Fin r := ⟨0,nonzero⟩
    have eq : zero.castSucc=(0 : Fin (r+1)) := Fin.ext rfl
    rw [←eq]
    change Fin.lastCases y (⇑a) zero.castSucc=x
    rw [Fin.lastCases_castSucc]
    exact start
  · change Fin.lastCases y (⇑a) (Fin.last r)=y
    exact Fin.lastCases_last
  intro i
  induction i using Fin.lastCases
  · change Fin.lastCases y (⇑a) (Fin.last r)∈S
    rwa [Fin.lastCases_last]
  rename_i i
  change Fin.lastCases y (⇑a) i.castSucc∈S
  rw [Fin.lastCases_castSucc]
  exact Finset.mem_of_mem_erase (elts _)

private theorem weave {n r : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (w : Fin (r+1)↪Fin n) (u : Fin r↪Fin n)
    (wA : ∀ i,w i∈A) (uB : ∀ i,u i∈B)
    (left : ∀ i,G.adj (w i.castSucc) (u i)=true)
    (right : ∀ i,G.adj (u i) (w i.succ)=true) :
    Nonempty (On (relation G) (2*r) (w 0) (w (Fin.last r)) (↑(A∪B) : Set (Fin n))) := by
  let step (i : Fin (2*r+1)) : Fin n :=
    if even : i.val%2=0 then w ⟨i.val/2,by have := i.isLt;omega⟩
    else u ⟨i.val/2,by have := i.isLt;omega⟩
  have injective : Function.Injective step := by
    intro i j eq
    have iSize := i.isLt
    have jSize := j.isLt
    unfold step at eq
    by_cases pi : i.val%2=0 <;> by_cases pj : j.val%2=0
    · rw [dif_pos pi,dif_pos pj] at eq
      have h := congrArg Fin.val (w.injective eq)
      change i.val/2=j.val/2 at h
      exact Fin.ext (by omega)
    · rw [dif_pos pi,dif_neg pj] at eq
      exact (Finset.disjoint_left.mp apart (wA _) (eq.symm ▸ uB _)).elim
    · rw [dif_neg pi,dif_pos pj] at eq
      exact (Finset.disjoint_left.mp apart (wA _) (eq ▸ uB _)).elim
    rw [dif_neg pi,dif_neg pj] at eq
    have h := congrArg Fin.val (u.injective eq)
    change i.val/2=j.val/2 at h
    exact Fin.ext (by omega)
  have begin : step 0=w 0 := by
    unfold step
    rw [dif_pos (show (0 : Fin (2*r+1)).val%2=0 by rfl)]
    congr 1
    apply Fin.ext
    change 0/2=0
    rfl
  have endAt : step (Fin.last (2*r))=w (Fin.last r) := by
    unfold step
    have good : (Fin.last (2*r)).val%2=0 := by change (2*r)%2=0;omega
    rw [dif_pos good]
    congr 1
    ext
    change (2*r)/2=r
    omega
  have leg (i : Fin (2*r)) : G.adj (step i.castSucc) (step i.succ)=true := by
    have iRoom := i.isLt
    unfold step
    by_cases parity : i.val%2=0
    · have leftEven : i.castSucc.val%2=0 := parity
      have rightOdd : i.succ.val%2≠0 := by change (i.val+1)%2≠0;omega
      rw [dif_pos leftEven,dif_neg rightOdd]
      let k : Fin r := ⟨i.val/2,by omega⟩
      have first : k.castSucc=⟨i.castSucc.val/2,by omega⟩ := Fin.ext rfl
      have last : k=⟨i.succ.val/2,by change (i.val+1)/2<r;omega⟩ := Fin.ext (by change i.val/2=(i.val+1)/2;omega)
      exact first ▸ last ▸ left k
    have leftOdd : i.castSucc.val%2≠0 := parity
    have rightEven : i.succ.val%2=0 := by change (i.val+1)%2=0;omega
    rw [dif_neg leftOdd,dif_pos rightEven]
    let k : Fin r := ⟨i.val/2,by omega⟩
    have first : k=⟨i.castSucc.val/2,by omega⟩ := Fin.ext rfl
    have last : k.succ=⟨i.succ.val/2,by change (i.val+1)/2<r+1;omega⟩ := Fin.ext (by change i.val/2+1=(i.val+1)/2;omega)
    exact first ▸ last ▸ right k
  refine ⟨⟨⟨step,injective,begin,endAt,leg⟩,?_⟩⟩
  intro i
  change step i∈(↑(A∪B) : Set (Fin n))
  unfold step
  split
  · exact Finset.mem_union_left B (wA _)
  exact Finset.mem_union_right A (uB _)

theorem even_path {n r : Nat} (G : Graph n) (A B : Finset (Fin n)) (apart : Disjoint A B)
    (nonzero : 0<r) (room : r+1≤A.card)
    (overlap : ∀ x∈A,∀ y∈A,x≠y → r≤(row G B x∩row G B y).card)
    {x y : Fin n} (hx : x∈A) (hy : y∈A) (ne : x≠y) :
    Nonempty (On (relation G) (2*r) x y (↑(A∪B) : Set (Fin n))) := by
  classical
  obtain ⟨w,start,last,covered⟩ := endpoints A nonzero room hx hy ne
  let options (i : Fin r) := row G B (w i.castSucc)∩row G B (w i.succ)
  have enough (i : Fin r) : r≤(options i).card := by
    apply overlap _ (covered i.castSucc) _ (covered i.succ)
    intro clash
    have eq := congrArg Fin.val (w.injective clash)
    change i.val=i.val+1 at eq
    omega
  have hall (S : Finset (Fin r)) : S.card≤(S.biUnion options).card := by
    by_cases empty : S=∅
    · simp [empty]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have fit := Finset.card_le_univ S
    rw [Fintype.card_fin] at fit
    exact fit.trans ((enough i).trans (Finset.card_le_card (fun x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)))
  obtain ⟨v,one,matched⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  let u : Fin r↪Fin n := ⟨v,one⟩
  have mark (i : Fin r) : u i∈options i := matched i
  have inB (i : Fin r) : u i∈B := (Finset.mem_filter.mp (Finset.mem_inter.mp (mark i)).1).1
  have first (i : Fin r) : G.adj (w i.castSucc) (u i)=true :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (mark i)).1).2
  have second (i : Fin r) : G.adj (u i) (w i.succ)=true :=
    (G.symm _ _).trans (Finset.mem_filter.mp (Finset.mem_inter.mp (mark i)).2).2
  obtain ⟨P⟩ := weave G apart w u covered inB first second
  exact ⟨⟨P.path.reframe start last,P.contained⟩⟩

theorem odd_path {n r : Nat} (G : Graph n) (A B : Finset (Fin n)) (apart : Disjoint A B)
    (nonzero : 0<r) (room : r+1≤A.card)
    (overlap : ∀ x∈A,∀ y∈A,x≠y → r+1≤(row G B x∩row G B y).card)
    {x y : Fin n} (hx : x∈A) (hy : y∈B) (degree : 2≤(row G A y).card) :
    Nonempty (On (relation G) (2*r+1) x y (↑(A∪B) : Set (Fin n))) := by
  classical
  let D := B.erase y
  have included : D⊆B := Finset.erase_subset _ _
  obtain ⟨z,hz,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset (Fin n)).card<(row G A y).card by simp;omega)
  obtain ⟨zA,edge⟩ := Finset.mem_filter.mp hz
  have enough (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈A) (ne : a≠b) :
      r≤(row G D a∩row G D b).card := by
    have count := overlap a ha b hb ne
    have exact : (row G B a∩row G B b).erase y=(row G D a∩row G D b) := by
      ext v
      simp [row,D,and_assoc,and_left_comm,and_comm]
    have floor : (row G B a∩row G B b).card-1≤((row G B a∩row G B b).erase y).card :=
      Finset.pred_card_le_card_erase
    rw [exact] at floor
    omega
  obtain ⟨P⟩ := even_path G A D (apart.mono (Finset.Subset.refl A) included) nonzero room enough
    hx zA (by simpa using fresh : z≠x).symm
  have clean (i : Fin (2*r+1)) : P.path.vertex i≠y := by
    intro eq
    have there : y∈A∪D := eq ▸ P.contained i
    rcases Finset.mem_union.mp there with a|b
    · exact Finset.disjoint_left.mp apart a hy
    exact (Finset.mem_erase.mp b).1 rfl
  let Q := P.path.snoc y clean ((G.symm _ _).trans edge)
  refine ⟨⟨Q,?_⟩⟩
  intro i
  induction i using Fin.lastCases
  · rw [Q.last]
    exact Finset.mem_union_right A hy
  rename_i j
  have eq : Q.vertex j.castSucc=P.path.vertex j := by simp [Q,RamseyC9.Graph.SimplePath.snoc]
  rw [eq]
  exact Finset.union_subset_union (Finset.Subset.refl A) included (P.contained j)

#print axioms even_path
#print axioms odd_path
end Erdos556External.C13SixDenseCutPaths
