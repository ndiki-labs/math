module
import all Erdos556External.TwoSideSixPaths

/-! Private #556, Christian Hissibini. r85 forest length adjustment:
truncate the last six-edge path by TWO-edge steps, preserving compatible
ends, actual support, disjointness and the compatible-vertex budget.
No forest existence or final target cycle is asserted by this consumer. -/
namespace Erdos556External.EvenPrefixForest
open Erdos556 Erdos556Splices DisjointSixPaths
set_option autoImplicit false

theorem chain_take {V : Type} {edge : V → V → Prop} (vertices : List V)
    (chain : Chain edge vertices) (n : Nat) : Chain edge (vertices.take n) := by
  apply CompatibleForestCycle.chain_of_steps
  intro i hi
  have bound : i+1<vertices.length := by simp only [List.length_take] at hi;omega
  simpa only [List.getElem_take] using IndexedPaths.chain_step chain i bound

theorem alternating_count {V : Type} (part : V → Bool) (b : Bool) (h : Nat)
    (vertices : List V) (size : vertices.length=2*h+1)
    (alternates : ∀ (i : Nat) (hi : i<vertices.length),
      part vertices[i]=(if i%2=0 then b else !b)) :
    (vertices.filter (fun x => decide (part x=b))).length=h+1 := by
  induction h generalizing vertices with
  | zero =>
    cases vertices with
    | nil => simp at size
    | cons x xs =>
      have empty : xs=[] := by apply List.eq_nil_of_length_eq_zero;simpa using size
      subst xs
      have first := alternates 0 (by simp)
      change part x=b at first
      simp [first]
  | succ h ih =>
    cases vertices with
    | nil => simp at size
    | cons x xs =>
      cases xs with
      | nil => simp at size
      | cons y ys =>
        have tailSize : ys.length=2*h+1 := by simp only [List.length_cons] at size;omega
        have first : part x=b := by
          have value := alternates 0 (by simp)
          change part x=b at value
          exact value
        have second : part y= !b := by
          have value := alternates 1 (by simp)
          change part y= !b at value
          exact value
        have tailAlt : ∀ (i : Nat) (hi : i<ys.length),part ys[i]=(if i%2=0 then b else !b) := by
          intro i hi
          have value := alternates (i+2) (by simp;omega)
          have modEq : (i+2)%2=i%2 := by omega
          change part ys[i]=(if (i+2)%2=0 then b else !b) at value
          simpa only [modEq] using value
        have tail := ih ys tailSize tailAlt
        cases b <;> simp_all

def EndpointPart {V : Type} (part : V → Bool) (b : Bool) (vertices : List V) : Prop :=
  ∀ x,vertices.head?=some x ∨ vertices.getLast?=some x → part x=b

theorem even_prefix {N r : Nat} {colour : EdgeColouring N} {part : Fin N → Bool}
    {red green : Fin 3} {preferred : Fin 3 → Bool}
    (p : Packet colour part red green preferred) (c : Fin 3) (same : p.shade=c)
    (positive : 0<r) (small : r≤3) :
    let vertices := p.vertices.take (2*r+1)
    Simple (fun x y => colour x y=c) vertices ∧ vertices.length=2*r+1 ∧
      EndpointPart part (preferred c) vertices ∧
      (vertices.filter (fun x => decide (part x=preferred c))).length=r+1 := by
  classical
  let vertices := p.vertices.take (2*r+1)
  have size : vertices.length=2*r+1 := by simp [vertices,p.size];omega
  have alt : ∀ (i : Nat) (hi : i<vertices.length),
      part vertices[i]=(if i%2=0 then preferred c else !(preferred c)) := by
    intro i hi
    have bound : i<p.vertices.length := by have := p.size;omega
    simpa only [vertices,List.getElem_take,same] using p.alternates i bound
  have chains : Chain (fun x y => colour x y=c) vertices := by
    simpa only [same] using chain_take p.vertices p.simple.2 (2*r+1)
  refine ⟨⟨(List.take_sublist _ _).nodup p.simple.1,chains⟩,size,?_,alternating_count part (preferred c) r vertices size alt⟩
  intro x endpoint
  rcases endpoint with first|last
  · have pos : 0<vertices.length := by omega
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem pos] at first
    have equal := Option.some.inj first
    have value : part vertices[0]=preferred c := by simpa using alt 0 pos
    exact equal ▸ value
  · have pos : vertices.length-1<vertices.length := by omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem pos] at last
    have equal := Option.some.inj last
    have value := alt (vertices.length-1) pos
    have even : (vertices.length-1)%2=0 := by omega
    rw [even] at value
    have actual : part vertices[vertices.length-1]=preferred c := by simpa using value
    exact equal ▸ actual

/-- Exact half-edge budget h uses ceil(h/3) even components, with
2h+t total vertices and h+t compatible vertices. All pieces remain an
ordered sublist of the actual supplied six-edge paths. -/
theorem truncate {N : Nat} {colour : EdgeColouring N} {part : Fin N → Bool}
    {red green : Fin 3} {preferred : Fin 3 → Bool}
    (packets : List (Packet colour part red green preferred)) (c : Fin 3)
    (same : ∀ p∈packets,p.shade=c) (h : Nat) (enough : h≤3*packets.length) :
    ∃ pieces : List (List (Fin N)),pieces.length=(h+2)/3 ∧
      pieces.flatten.length=2*h+pieces.length ∧
      pieces.flatten.Sublist (packets.map Packet.vertices).flatten ∧
      (∀ p∈pieces,p≠[] ∧ Chain (fun x y => colour x y=c) p ∧ EndpointPart part (preferred c) p) ∧
      (pieces.flatten.filter (fun x => decide (part x=preferred c))).length=h+pieces.length := by
  classical
  induction packets generalizing h with
  | nil =>
    have zero : h=0 := by simpa using enough
    subst h
    exact ⟨[],rfl,rfl,List.Sublist.refl [],by simp,rfl⟩
  | cons p ps ih =>
    by_cases zero : h=0
    · subst h
      exact ⟨[],rfl,rfl,List.nil_sublist _,by simp,rfl⟩
    by_cases small : h≤3
    · let v := p.vertices.take (2*h+1)
      obtain ⟨simple,size,ends,count⟩ := even_prefix p c (same p (by simp)) (by omega) small
      change v.length=2*h+1 at size
      change Simple (fun x y => colour x y=c) v at simple
      change EndpointPart part (preferred c) v at ends
      change (v.filter (fun x => decide (part x=preferred c))).length=h+1 at count
      have number : (h+2)/3=1 := by omega
      refine ⟨[v],by simp [number],by simpa only [List.flatten_singleton,List.length_singleton] using size,?_,?_,?_⟩
      · simpa only [v,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons] using
          (List.take_sublist (2*h+1) p.vertices).trans (List.sublist_append_left _ (ps.map Packet.vertices).flatten)
      · intro q hq
        have equal : q=v := by simpa using hq
        subst q
        exact ⟨by intro empty;simp [empty] at size,simple.2,ends⟩
      · simpa only [List.flatten_singleton,List.length_singleton] using count
    · obtain ⟨tail,tailCount,tailSize,tailSub,tailGood,tailCompatible⟩ := ih
        (fun q hq => same q (List.mem_cons_of_mem p hq)) (h-3) (by simp only [List.length_cons] at enough;omega)
      obtain ⟨simple,size,ends,count⟩ := even_prefix p c (same p (by simp)) (show 0<3 by decide) (Nat.le_refl 3)
      have full : p.vertices.take (2*3+1)=p.vertices := List.take_of_length_le (by have := p.size;omega)
      rw [full] at simple size ends count
      have number : (h+2)/3=tail.length+1 := by omega
      refine ⟨p.vertices::tail,by simp [number],?_,?_,?_,?_⟩
      · simp only [List.flatten_cons,List.length_append,List.length_cons]
        omega
      · change (p.vertices++tail.flatten).Sublist (p.vertices++(ps.map Packet.vertices).flatten)
        exact tailSub.append_left _
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|later
        · exact ⟨by intro empty;simp [empty] at size,simple.2,ends⟩
        · exact tailGood q later
      · simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
        omega

#print axioms Erdos556External.EvenPrefixForest.truncate
end Erdos556External.EvenPrefixForest
