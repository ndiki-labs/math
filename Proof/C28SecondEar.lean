module
public meta import Lean.PrivateName
import all C28ClosedOutsideClique
import all C28EarCounting
import all C28EarAugment
import all C30BlockSupport

namespace Erdos556External.C28SecondEar
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u

macro "oldBlock%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30BlockSupport name.getId))

theorem enlarge {V : Type u} [Fintype V] {p δ threshold stock : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (B core : Finset (Outside P)) (sub : core⊆B)
    (Bsize : B.card=threshold+1) (coreSize : threshold≤core.card)
    (safe : C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) B)
    (high : ∀ x∈core,threshold≤outsideContacts P x.val)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (inside : ∀ v,stock≤degree (GraphPathComponents.outsideGraph G P).Adj v)
    (budget : Fintype.card (Outside P)<threshold+1+(threshold-3)*stock)
    (large : 7≤threshold) (packing : p+5≤4*(δ-(threshold-1)))
    (lo : 16≤p) (hi : p≤25) (absent : ¬Extends P) :
    ∃ S : Finset (Outside P),B⊆S ∧ threshold+2≤S.card ∧
      C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) S := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let attached (x : Outside P) : Prop := ∃ y,y∉B ∧ H.Adj x y
  let A := core.filter attached
  let closed := core \ A
  have A_sub : A⊆core := Finset.filter_subset _ _
  have paid : closed.card=core.card-A.card := Finset.card_sdiff_of_subset A_sub
  by_cases four : 4≤closed.card
  · obtain ⟨choose⟩ : Nonempty (Fin 4 ↪ ↥closed) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using four)
    let w (i : Fin 4) : Outside P := (choose i).val
    have once : Function.Injective w := fun i j eq=>choose.injective (Subtype.ext eq)
    have old (i : Fin 4) : w i∈core := (Finset.mem_sdiff.mp (choose i).property).1
    have trapped (i : Fin 4) (y : Outside P) (edge : H.Adj (w i) y) : y∈B := by
      by_contra loose
      exact (Finset.mem_sdiff.mp (choose i).property).2
        (Finset.mem_filter.mpr ⟨old i,⟨y,loose,edge⟩⟩)
    let neighbors (i : Fin 4) : Finset (Outside P) := Finset.univ.filter (H.Adj (w i))
    have neighCard (i : Fin 4) : (neighbors i).card=outsideContacts P (w i).val := by
      change (neighbors i).card=Fintype.card {y : Outside P // H.Adj (w i) y}
      exact (Fintype.card_of_subtype (neighbors i) (fun _=>by simp [neighbors])).symm
    have exactNeighbors (i : Fin 4) : neighbors i=B.erase (w i) := by
      have allowed : neighbors i⊆B.erase (w i) := by
        intro y mem
        have edge := (Finset.mem_filter.mp mem).2
        exact Finset.mem_erase.mpr ⟨edge.ne',trapped i y edge⟩
      apply Finset.eq_of_subset_of_card_le allowed
      rw [Finset.card_erase_of_mem (sub (old i)),Bsize,neighCard]
      exact high _ (old i)
    have clique (i j : Fin 4) (different : i≠j) : G.Adj (w i).val (w j).val := by
      have entry : w j∈B.erase (w i) :=
        Finset.mem_erase.mpr ⟨fun e=>different (once e.symm),sub (old j)⟩
      rw [←exactNeighbors i] at entry
      exact (Finset.mem_filter.mp entry).2
    have heavy (i : Fin 4) : δ-threshold≤contacts P (w i).val := by
      have exact : outsideContacts P (w i).val=threshold := by
        rw [←neighCard,exactNeighbors,Finset.card_erase_of_mem (sub (old i)),Bsize]
        omega
      have degree := degree_split P (w i).val
      have needed := minimum (w i).val
      omega
    exact False.elim (absent (C28ClosedOutsideClique.forces_extension G P (fun i=>(w i).val)
      (fun i j e=>once (Subtype.ext e)) (fun i k=>(w i).property k) clique heavy (by omega) packing lo hi))
  have ample : threshold-3≤A.card := by omega
  have enough := Nat.mul_le_mul_right stock ample
  obtain ⟨a,aB,b,bB,ab,E,ear⟩ := C28EarCounting.exists_from_subset H B A (A_sub.trans sub)
    inside (fun x hx=>(Finset.mem_filter.mp hx).2) (by omega)
  obtain ⟨S,increased,amount,ready⟩ := C28EarAugment.adjoin H B safe aB bB ab E ear
  exact ⟨S,increased,by omega,ready⟩

theorem support {V : Type u} [Fintype V] {p δ threshold arrivals stock : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (D : EvenExteriorBlock.Block G P threshold)
    (large : 7≤threshold) (fit : arrivals≤threshold+2)
    (high : ∀ i,threshold≤outsideContacts P (D.labels i).val)
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (stockFit : stock+(p+2)/2≤δ) (positive : 1≤stock)
    (budget : Fintype.card V<p+1+threshold+1+(threshold-3)*stock)
    (packing : p+5≤4*(δ-(threshold-1))) (lo : 16≤p) (hi : p≤25) :
    ∃ S : Finset V,arrivals≤S.card ∧ (∀ k,P.vertex k∉S) ∧ C30EarAugment.SafeSupport G S := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let B := (oldBlock% Erdos556External.C30BlockSupport.blockSupport) D
  have Bsize : B.card=D.order := (oldBlock% Erdos556External.C30BlockSupport.card_block) D
  have Bsafe : C30EarAugment.SafeSupport H B :=
    (oldBlock% Erdos556External.C30BlockSupport.safe_block) D large
  have package (S : Finset (Outside P)) (enough : arrivals≤S.card)
      (safe : C30EarAugment.SafeSupport H S) :
      ∃ T : Finset V,arrivals≤T.card ∧ (∀ k,P.vertex k∉T) ∧ C30EarAugment.SafeSupport G T := by
    refine ⟨S.image Subtype.val,?_,?_,(oldBlock% Erdos556External.C30BlockSupport.lift_safe) S safe⟩
    · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    intro k mem
    obtain ⟨v,_,same⟩ := Finset.mem_image.mp mem
    exact v.property k same.symm
  by_cases enough : arrivals≤B.card
  · exact package B enough Bsafe
  have inside (v : Outside P) : stock≤degree H.Adj v := by
    have split := degree_split P v.val
    have sparse := BicycleLengthBound.contacts_sparse G P absent v.val v.property
    have old := minimum v.val
    change stock≤outsideContacts P v.val
    omega
  have count := card_outside P
  have paid : Fintype.card (Outside P)<threshold+1+(threshold-3)*stock := by omega
  have coreHigh (x : Outside P) (mem : x∈B) : threshold≤outsideContacts P x.val := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈Finset.univ.image D.labels from mem)
    exact high i
  have start : ∃ S : Finset (Outside P),B⊆S ∧ threshold+1≤S.card ∧ C30EarAugment.SafeSupport H S := by
    by_cases short : D.order=threshold
    · have good : Fintype.card (Outside P)<B.card+B.card*stock := by
        rw [Bsize,short]
        have gained : (threshold-3)*stock+stock≤threshold*stock := by
          calc
            (threshold-3)*stock+stock=(threshold-3+1)*stock := by rw [Nat.add_mul,Nat.one_mul]
            _≤threshold*stock := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨S,contains,more,stable⟩ :=
        C30EarAugment.augment_small_block H B Bsafe inside
          ((oldBlock% Erdos556External.C30BlockSupport.external_neighbor) D short high) good
      exact ⟨S,contains,by omega,stable⟩
    have include' : B⊆B := fun _ h=>h
    exact ⟨B,include',by have order:=D.large;omega,Bsafe⟩
  obtain ⟨S,include',size,stay⟩ := start
  by_cases soon : arrivals≤S.card
  · exact package S soon stay
  obtain ⟨T,_,count,stable⟩ := enlarge G P S B include' (by omega) (by have order:=D.large;omega)
    stay coreHigh minimum inside paid large packing lo hi absent
  exact package T (fit.trans count) stable

#print axioms enlarge
#print axioms support
end Erdos556External.C28SecondEar
