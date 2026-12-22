module
import all C28JoinedPairContacts

namespace Erdos556External.C28ClosedOutsideClique
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

private theorem routes_of_clique {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4 → V)
    (once : Function.Injective W) (off : ∀ a i,P.vertex i≠W a)
    (complete : ∀ a b,a≠b → G.Adj (W a) (W b)) :
    C28JoinedPairContacts.Routes G P W := by
  classical
  intro a b ne r low high
  let rest := ((Finset.univ : Finset (Fin 4)).erase a).erase b
  have bIn : b∈(Finset.univ : Finset (Fin 4)).erase a :=
    Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have cardRest : rest.card=2 := by
    rw [Finset.card_erase_of_mem bIn,Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ,Fintype.card_fin]
  obtain ⟨select⟩ : Nonempty (Fin 2 ↪ ↥rest) :=
    Function.Embedding.nonempty_of_card_le (by simp [cardRest])
  let x := (select 0).val
  let y := (select 1).val
  have xy : x≠y := fun eq=>(by decide : (0 : Fin 2)≠1) (select.injective (Subtype.ext eq))
  have xa : x≠a := (Finset.mem_erase.mp (Finset.mem_erase.mp (select 0).property).2).1
  have xb : x≠b := (Finset.mem_erase.mp (select 0).property).1
  have ya : y≠a := (Finset.mem_erase.mp (Finset.mem_erase.mp (select 1).property).2).1
  have yb : y≠b := (Finset.mem_erase.mp (select 1).property).1
  have mapNe {i j : Fin 4} (h : i≠j) : W i≠W j := fun eq=>h (once eq)
  rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl
  · let Q : Path G.Adj 2 := Erdos556.IndexedPaths.ofList [W a,W b]
        ⟨by simp [mapNe ne],.cons (complete a b ne) (.single _)⟩ rfl
    refine ⟨Q,rfl,rfl,?_⟩
    intro i j
    have choices : j.val=0 ∨ j.val=1 := by have top:=j.isLt;omega
    rcases choices with eq|eq
    · simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off a i
    simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off b i
  · let Q : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [W a,W x,W b]
        ⟨by simp [mapNe ne,mapNe xa.symm,mapNe xb],
          .cons (complete a x xa.symm) (.cons (complete x b xb) (.single _))⟩ rfl
    refine ⟨Q,rfl,rfl,?_⟩
    intro i j
    have choices : j.val=0 ∨ j.val=1 ∨ j.val=2 := by have top:=j.isLt;omega
    rcases choices with eq|eq|eq
    · simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off a i
    · simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off x i
    simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off b i
  let Q : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [W a,W x,W y,W b]
        ⟨by simp [mapNe ne,mapNe xa.symm,mapNe ya.symm,mapNe xb,mapNe yb,mapNe xy],
          .cons (complete a x xa.symm) (.cons (complete x y xy) (.cons (complete y b yb) (.single _)))⟩ rfl
  refine ⟨Q,rfl,rfl,?_⟩
  intro i j
  have choices : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by have top:=j.isLt;omega
  rcases choices with eq|eq|eq|eq
  · simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off a i
  · simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off x i
  · simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off y i
  simpa [Q,Erdos556.IndexedPaths.ofList,eq] using off b i

theorem contacts_bound {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4 → V)
    (once : Function.Injective W) (off : ∀ a i,P.vertex i≠W a)
    (complete : ∀ a b,a≠b → G.Adj (W a) (W b)) (absent : ¬Extends P) :
    (∑ a : Fin 4,contacts P (W a))≤4*(p/5+1) := by
  classical
  let branches := routes_of_clique G P W once off complete
  let C := {a : Fin 4×Fin (p+1) // G.Adj (W a.1) (P.vertex a.2)}
  let key (x : C) : Nat := x.val.2.val/5
  let tile (k : Nat) : Finset C := Finset.univ.filter (fun x=>key x=k)
  have small (k : Nat) : (tile k).card≤4 := by
    let S := ↥(tile k)
    let r (x : S) : Fin 4 := x.val.val.1
    let c (x : S) : Fin (p+1) := x.val.val.2
    have spans (x : S) : 5*k≤(c x).val ∧ (c x).val<5*k+5 := by
      have here := (Finset.mem_filter.mp x.property).2
      change (c x).val/5=k at here
      omega
    have incompat (x y : S) (early : (c x).val<(c y).val) :
        (c x).val+2≤(c y).val ∧ r x=r y := by
      obtain ⟨difference,far⟩ := C28JoinedPairContacts.contact_gap G P W off branches absent
        early x.val.property y.val.property
      refine ⟨by omega,?_⟩
      by_contra ne
      have long := far ne
      have left := spans x
      have right := spans y
      omega
    by_cases two : ∃ x y : S,c x=c y ∧ r x≠r y
    · obtain ⟨x,y,col,row⟩ := two
      have sameCol (z : S) : c z=c x := by
        by_contra different
        have gap := Ne.lt_or_gt (fun eq=>different (Fin.ext eq) : (c z).val≠(c x).val)
        rcases gap with first|last
        · have one := (incompat z x first).2
          have other := (incompat z y (by rwa [←col])).2
          exact row (one.symm.trans other)
        have one := (incompat x z last).2
        have other := (incompat y z (by rwa [←col])).2
        exact row (one.trans other.symm)
      have inject : Function.Injective r := by
        intro u v eq
        exact Subtype.ext (Subtype.ext (Prod.ext eq ((sameCol u).trans (sameCol v).symm)))
      simpa only [S,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective r inject
    have single : Function.Injective c := by
      intro x y eq
      have row : r x=r y := by by_contra ne;exact two ⟨x,y,eq,ne⟩
      exact Subtype.ext (Subtype.ext (Prod.ext row eq))
    let encode (x : S) : Fin 5 := ⟨(c x).val-5*k,by have room:=spans x;omega⟩
    have oneMissing : ∃ i : Fin 5,∀ x : S,encode x≠i := by
      by_cases hasZero : ∃ x : S,encode x=0
      swap
      · exact ⟨0,fun x h=>hasZero ⟨x,h⟩⟩
      obtain ⟨x,hx⟩ := hasZero
      refine ⟨1,?_⟩
      intro y hy
      have a := spans x
      have b := spans y
      have xx := congrArg Fin.val hx
      have yy := congrArg Fin.val hy
      change (c x).val-5*k=0 at xx
      change (c y).val-5*k=1 at yy
      have room := (incompat x y (by omega)).1
      omega
    obtain ⟨i,missing⟩ := oneMissing
    let map (x : S) : ↥((Finset.univ : Finset (Fin 5)).erase i) :=
      ⟨encode x,Finset.mem_erase.mpr ⟨missing x,Finset.mem_univ _⟩⟩
    have inj : Function.Injective map := by
      intro x y eq
      have value := congrArg (fun z : ↥((Finset.univ : Finset (Fin 5)).erase i)=>z.val.val) eq
      change (c x).val-5*k=(c y).val-5*k at value
      have left := spans x
      have right := spans y
      exact single (Fin.ext (by omega))
    have numbers := Fintype.card_le_of_injective map inj
    simpa only [S,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
      Fintype.card_fin] using numbers
  have maps : Set.MapsTo key (↑(Finset.univ : Finset C)) (↑(Finset.range (p/5+1))) := by
    intro x _
    apply Finset.mem_range.mpr
    have cap := x.val.2.isLt
    change x.val.2.val/5<p/5+1
    omega
  have mass := Finset.card_eq_sum_card_fiberwise maps
  change (Finset.univ : Finset C).card=∑ k∈Finset.range (p/5+1),(tile k).card at mass
  have raw := Finset.sum_le_sum (s:=Finset.range (p/5+1)) (fun k _=>small k)
  simp only [Finset.sum_const_nat (fun _ _=>rfl),Finset.card_range,Nat.mul_comm] at raw
  let Swapped := Σ a : Fin 4,{i : Fin (p+1) // G.Adj (W a) (P.vertex i)}
  let iso : Swapped ≃ C :=
    ⟨fun t=>⟨(t.1,t.2.val),t.2.property⟩,fun t=>⟨t.val.1,⟨t.val.2,t.property⟩⟩,
      by rintro ⟨a,i,e⟩;rfl,by rintro ⟨⟨a,i⟩,e⟩;rfl⟩
  have equal := Fintype.card_congr iso
  dsimp only [Swapped] at equal
  rw [Fintype.card_sigma] at equal
  change (∑ a : Fin 4,contacts P (W a))=Fintype.card C at equal
  rw [Finset.card_univ] at mass
  omega

theorem forces_extension {V : Type u} [Fintype V] {p δ threshold : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4 → V)
    (once : Function.Injective W) (off : ∀ a i,P.vertex i≠W a)
    (complete : ∀ a b,a≠b → G.Adj (W a) (W b))
    (heavy : ∀ a,δ-threshold≤contacts P (W a)) (positive : 1≤threshold)
    (budget : p+5≤4*(δ-(threshold-1))) (lower : 16≤p) (upper : p≤25) : Extends P := by
  by_contra absent
  have high := contacts_bound G P W once off complete absent
  have low := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun a _=>heavy a)
  simp only [Finset.sum_const_nat (fun _ _=>rfl),Finset.card_univ,Fintype.card_fin] at low
  have strict : p/5+1<δ-threshold := by
    rcases (show p/5=1 ∨ p/5=2 ∨ p/5=3 ∨ p/5=4 ∨ p/5=5 by omega)
      with h|h|h|h|h <;> omega
  omega

#print axioms contacts_bound
#print axioms forces_extension
end Erdos556External.C28ClosedOutsideClique
