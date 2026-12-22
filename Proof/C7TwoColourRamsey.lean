module
import all C7TwoColourLongCycle
import all C7TwoColourEven
import all Erdos556.Statement

/-! The C7 instance of Bondy–Erdős Theorem 2, and the exact bipartite
colour branch of the three-colour C7 argument at order 25. -/
namespace Erdos556External.C7TwoColourRamsey

open C7BondyErdosShortening
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem odd_lower {c : Fin 13→Fin 13→Bool} (symm : Symmetric c)
    (m : Fin 3) (shade : Bool) (mono : Mono c (order m) shade) : ∃ j,Mono c (order m-1) j := by
  obtain ⟨f,inj,edges⟩ := mono
  obtain ⟨j,g,one,route⟩ := odd_step m (fun i j=>c (f i) (f j)) shade (fun i j=>symm (f i) (f j)) edges
  exact ⟨j,f∘g,inj.comp one,route⟩

private theorem from_long {c : Fin 13→Fin 13→Bool} (symm : Symmetric c) :
    ∀ (k : Nat),7≤k → Mono c k true ∨ Mono c k false → ∃ shade,Mono c 7 shade := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro lower haveCycle
    have present : ∃ shade,Mono c k shade := haveCycle.elim (fun h=>⟨true,h⟩) (fun h=>⟨false,h⟩)
    obtain ⟨j,M⟩ := present
    have max : k≤13 := by obtain ⟨f,inj,_⟩ := M; simpa using Fintype.card_le_of_injective f inj
    have typeOf (k' : Nat) (h : k'<k) (hr : 7≤k') (p : ∃ s,Mono c k' s) : ∃ s,Mono c 7 s := by
      obtain ⟨s,cycle⟩ := p
      cases s
      · exact ih _ h hr (.inr cycle)
      exact ih _ h hr (.inl cycle)
    have length : k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13 := by omega
    rcases length with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨j,M⟩
    · exact (C7TwoColourEven.shorten_or_finish symm 0 j M).elim
        (typeOf 7 (by decide) (by decide)) id
    · exact typeOf 8 (by decide) (by decide) (odd_lower symm 0 j M)
    · exact (C7TwoColourEven.shorten_or_finish symm 1 j M).elim
        (typeOf 9 (by decide) (by decide)) id
    · exact typeOf 10 (by decide) (by decide) (odd_lower symm 1 j M)
    · exact (C7TwoColourEven.shorten_or_finish symm 2 j M).elim
        (typeOf 11 (by decide) (by decide)) id
    exact typeOf 12 (by decide) (by decide) (odd_lower symm 2 j M)

theorem two_colour (c : Fin 13→Fin 13→Bool) (symm : Symmetric c) : ∃ j,Mono c 7 j := by
  obtain ⟨j,k,lower,v,inj,edges⟩ := C7TwoColourLongCycle.recruited c symm
  apply from_long symm k lower
  have cycle : Mono c k j := ⟨v,inj,fun i=>(edges i).2⟩
  cases j
  · exact .inr cycle
  exact .inl cycle

private theorem omitted_colour (c : Erdos556.EdgeColouring 25)
    (symm : ∀ x y,c x y=c y x) {A : Finset (Fin 25)} (room : 13≤A.card) (lost : Fin 3)
    (missing : ∀ x∈A,∀ y∈A,x≠y→c x y≠lost) : Erdos556.MonochromaticCycle 7 c := by
  classical
  let w (i : Fin 13) := (Finset.equivFin A).symm (Fin.castLEEmb room i)
  let f (i : Fin 13) := (w i).val
  have inj : Function.Injective f :=
    Subtype.val_injective.comp ((Finset.equivFin A).symm.injective.comp (Fin.castLEEmb room).injective)
  let first := Erdos556.next lost
  have both : first≠lost := (Erdos556.next_ne (by decide) lost).symm
  let code (x y : Fin 13) := decide (c (f x) (f y)=first)
  obtain ⟨shade,v,injective,step⟩ := two_colour code (fun x y=>congrArg (fun t=>decide (t=first)) (symm (f x) (f y)))
  have avoid (i : Fin 7) : c (f (v i)) (f (v (Erdos556.next i)))≠lost :=
    missing _ (w _).property _ (w _).property (fun eq=>Erdos556.next_ne (by decide) i (injective (inj eq)))
  have remains : ∀ a b x y : Fin 3,a≠b→x≠a→y≠a→x≠b→y≠b→x=y := by decide +kernel
  cases shade
  · let base := c (f (v 0)) (f (v (Erdos556.next 0)))
    have label (i : Fin 7) : c (f (v i)) (f (v (Erdos556.next i)))≠first := by
      intro eq
      have known := step i
      change decide (c (f (v i)) (f (v (Erdos556.next i)))=first)=false at known
      simp [eq] at known
    refine ⟨f∘v,inj.comp injective,base,?_⟩
    intro i
    exact remains lost first _ _ both.symm (avoid i) (avoid 0) (label i) (label 0)
  refine ⟨f∘v,inj.comp injective,first,?_⟩
  intro i
  exact of_decide_eq_true (step i)

theorem for_bipartite_colour (c : Erdos556.EdgeColouring 25) (symm : ∀ x y,c x y=c y x)
    (lost : Fin 3) (part : Fin 25 → Bool)
    (across : ∀ x y,x≠y→c x y=lost→part x≠part y) :
    Erdos556.MonochromaticCycle 7 c := by
  classical
  let A := (Finset.univ : Finset (Fin 25)).filter fun x=>part x=true
  let B := (Finset.univ : Finset (Fin 25)).filter fun x=>¬part x=true
  have count : A.card+B.card=25 := by
    simpa [A,B] using Finset.card_filter_add_card_filter_not (s:= (Finset.univ : Finset (Fin 25))) (fun x=>part x=true)
  by_cases h : 13≤A.card
  · refine omitted_colour c symm h lost ?_
    intro x hx y hy ne shade
    have ha : part x=true := (Finset.mem_filter.mp hx).2
    have hb : part y=true := (Finset.mem_filter.mp hy).2
    exact across _ _ ne shade (ha.trans hb.symm)
  refine omitted_colour c symm (A:=B) (by omega) lost ?_
  intro x hx y hy ne shade
  have ha : part x≠true := (Finset.mem_filter.mp hx).2
  have hb : part y≠true := (Finset.mem_filter.mp hy).2
  apply across _ _ ne shade
  cases hpx : part x <;> cases hpy : part y <;> simp_all

#print axioms two_colour
#print axioms for_bipartite_colour
end Erdos556External.C7TwoColourRamsey
