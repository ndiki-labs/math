module
import all C7TenLayout

namespace Erdos556External.C7TenReturn
open Erdos556 RamseyC9 C7TenLayout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def Independent (G : Graph 25) (A : Finset (Fin 25)) : Prop :=
  ∀ x∈A,∀ y∈A,¬G.Adj x y

def Thin (G : Graph 25) (A B : Finset (Fin 25)) : Prop :=
  ∀ y∈B,(A.filter (G.Adj y)).card≤1

def Break (G : Graph 25) (A B : Finset (Fin 25)) : Prop :=
  ∀ x∈A,(∀ y∈B,G.Adj x y)→∃ u∈B,∃ v∈B,u≠v ∧ ¬G.Adj u v

noncomputable def pick {n k : Nat} (S : Finset (Fin n)) (large : k≤S.card) : Fin k ↪ Fin n :=
  ((Fin.castLEEmb large).trans (Finset.equivFin S).symm.toEmbedding).trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem picked {n k : Nat} (S : Finset (Fin n)) (large : k≤S.card) (i : Fin k) :
    pick S large i∈S := ((Finset.equivFin S).symm (Fin.castLEEmb large i)).property

variable {A B : Finset (Fin 25)} {G : Graph 25}
theorem outside {k : Nat} (v : Fin k ↪ Fin 25) (whereAt : ∀ i,v i∈A∪B)
    (size : B.card=3) :
    ((Finset.univ : Finset (Fin k)).filter fun i=>v i∉A).card≤3 := by
  rw [←size]
  apply Finset.card_le_card_of_injOn v
  · intro i hi
    exact (Finset.mem_union.mp (whereAt i)).resolve_left (Finset.mem_filter.mp hi).2
  exact v.injective.injOn

private theorem contacts (v : Fin 7 ↪ Fin 25) (whereAt : ∀ i,v i∈A∪B)
    (indep : Independent G A) (thin : Thin G A B)
    (a : Fin 4 ↪ Fin 7) (large : ∀ i,v (a i)∈A) (x : Fin 7) :
    ∃ d : Fin 5,∀ h : Fin 4,G.Adj (v x) (v (a h)) ↔ h.val=d.val := by
  by_cases hit : ∃ h,G.Adj (v x) (v (a h))
  · obtain ⟨h,active⟩ := hit
    have small := (Finset.mem_union.mp (whereAt x)).resolve_left
      (fun hx=>indep _ hx _ (large h) active)
    refine ⟨⟨h.val,by omega⟩,fun i=>⟨fun edge=>?_,fun e=>?_⟩⟩
    · have eq := Finset.card_le_one.mp (thin _ small)
        _ (Finset.mem_filter.mpr ⟨large i,edge⟩) _ (Finset.mem_filter.mpr ⟨large h,active⟩)
      exact congrArg Fin.val (a.injective (v.injective eq))
    · have eq : i=h := Fin.ext e
      exact eq.symm ▸ active
  refine ⟨4,fun h=>⟨fun edge=>(hit ⟨h,edge⟩).elim,fun eq=>?_⟩⟩
  change h.val=4 at eq
  omega

theorem returns (colour : Erdos556.EdgeColouring 25) (symm : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (z : Fin 13 ↪ Fin 25) (domain : ∀ i,z i∈A∪B) (size : B.card=3)
    (indep : Independent (colourGraph colour symm red) A)
    (thin : Thin (colourGraph colour symm red) A B) (stop : Break (colourGraph colour symm red) A B) :
    C7ScarceColourThirteen.Returns colour red z := by
  intro f
  let G := colourGraph colour symm red
  let v := f.trans z
  have covered (i : Fin 7) : v i∈A∪B := domain _
  let main := Finset.univ.filter fun i=>v i∈A
  have enough : 4≤main.card := by
    have small := outside v covered size
    have partition := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i=>v i∈A)
    change main.card+_= _ at partition
    simp only [Finset.card_univ,Fintype.card_fin] at partition
    omega
  let a := pick main enough
  have large (i : Fin 4) : v (a i)∈A := (Finset.mem_filter.mp (picked main enough i)).2
  let rest := (Finset.univ.map a)ᶜ
  have amount : 3≤rest.card := by simp [rest,Finset.card_compl]
  let b := pick rest amount
  have apart (i : Fin 4) (j : Fin 3) : a i≠b j := by
    intro eq
    exact (Finset.mem_compl.mp (picked rest amount j)) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  let labels : Label ↪ Fin 7 := ⟨Sum.elim a b,by
    intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (a.injective eq)
      | inr j => exact (apart i j eq).elim
    | inr i =>
      cases j with
      | inl j => exact (apart j i eq.symm).elim
      | inr j => exact congrArg Sum.inr (b.injective eq)⟩
  choose d matchD using (fun j=>contacts v covered indep thin a large (b j))
  have pair : ∃ i j : Fin 3, ¬G.Adj (v (b i)) (v (b j)) ∧
      ((∀ x,d x=d 0) → (d 0).val<4 → i≠j) := by
    by_cases all : (∀ x,d x=d 0) ∧ (d 0).val<4
    · let h : Fin 4 := ⟨(d 0).val,all.2⟩
      have link (j) : G.Adj (v (b j)) (v (a h)) := (matchD j h).mpr (congrArg Fin.val (all.1 j).symm)
      have full : Finset.univ.map (b.trans v)=B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_union.mp (covered (b j))).resolve_left
            (fun onA=>indep _ onA _ (large h) (link j))
        simp [size]
      have coord (x) (hx : x∈B) : ∃ j,v (b j)=x := by
        rw [←full] at hx
        obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hx
        exact ⟨j,eq⟩
      obtain ⟨x,hx,y,hy,diff,notEdge⟩ := stop _ (large h) (by
        intro x hx
        obtain ⟨j,rfl⟩ := coord x hx
        exact G.symmetric (link j))
      obtain ⟨i,rfl⟩ := coord x hx
      obtain ⟨j,rfl⟩ := coord y hy
      exact ⟨i,j,notEdge,fun _ _ eq=>diff (congrArg (fun w=>v (b w)) eq)⟩
    exact ⟨0,0,fun e=>e.1 rfl,fun one two=>(all ⟨one,two⟩).elim⟩
  obtain ⟨i,j,absent,ready⟩ := pair
  obtain ⟨p,clear⟩ := arrange d i j ready
  have safe (s t : Label) (guard : Safe d i j s t) : ¬G.Adj (v (labels s)) (v (labels t)) := by
    cases s with
    | inl x =>
      cases t with
      | inl y => exact indep _ (large x) _ (large y)
      | inr y => exact fun e=>guard ((matchD y x).mp (G.symmetric e))
    | inr x =>
      cases t with
      | inl y => exact fun e=>guard ((matchD x y).mp e)
      | inr y =>
        rcases guard with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact absent
        exact fun e=>absent (G.symmetric e)
  refine ⟨p.trans labels,fun k same=>safe _ _ (clear k) ⟨?_,same⟩⟩
  exact fun eq=>(by decide +kernel : ∀ k : Fin 7,k≠Erdos556.next k) k
    (p.injective (labels.injective (v.injective eq)))

#print axioms returns
end Erdos556External.C7TenReturn
