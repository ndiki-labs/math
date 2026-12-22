module
import all Erdos556External.TwoSideEvenPaths291
import all Erdos556External.EvenPrefixForest

/-! Private R70 exact even-prefix forest, Christian Hissibini.
Source r85: trim only by pairs of edges, preserving the endpoint part
and exact compatible-vertex count. Shared structural proof for six/eight
edges; only the natural-number divisions specialize to H=3 or H=4.
Necessary cycle consumer, not recruited forest or Ramsey closure. -/
namespace Erdos556External.EvenPacketPrefix291
open Erdos556 Erdos556Splices DisjointEvenPaths291
open EvenPrefixForest (EndpointPart)
set_option autoImplicit false

theorem even_prefix {N r H : Nat} {colour : EdgeColouring N} {part : Fin N → Bool}
    {red green : Fin 3} {preferred : Fin 3 → Bool}
    (p : DisjointEvenPaths291.Packet H colour part red green preferred) (c : Fin 3) (same : p.shade=c)
    (positive : 0<r) (small : r≤H) :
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
    simpa only [same] using EvenPrefixForest.chain_take p.vertices p.simple.2 (2*r+1)
  refine ⟨⟨(List.take_sublist _ _).nodup p.simple.1,chains⟩,size,?_,EvenPrefixForest.alternating_count part (preferred c) r vertices size alt⟩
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

/-- Exact half-edge budget h uses ceil(h/H) even components, with
2h+t total vertices and h+t compatible vertices. All pieces remain an
ordered sublist of the actual supplied even paths. -/
theorem truncate {N H : Nat} {colour : EdgeColouring N} {part : Fin N → Bool}
    {red green : Fin 3} {preferred : Fin 3 → Bool}
    (packets : List (DisjointEvenPaths291.Packet H colour part red green preferred)) (c : Fin 3)
    (same : ∀ p∈packets,p.shade=c) (halfChoice : H=3 ∨ H=4)
    (h : Nat) (enough : h≤H*packets.length) :
    ∃ pieces : List (List (Fin N)),pieces.length=(h+H-1)/H ∧
      pieces.flatten.length=2*h+pieces.length ∧
      pieces.flatten.Sublist (packets.map Packet.vertices).flatten ∧
      (∀ p∈pieces,p≠[] ∧ Chain (fun x y => colour x y=c) p ∧ EndpointPart part (preferred c) p) ∧
      (pieces.flatten.filter (fun x => decide (part x=preferred c))).length=h+pieces.length := by
  classical
  induction packets generalizing h with
  | nil =>
    have zero : h=0 := by simpa using enough
    subst h
    refine ⟨[],?_,rfl,List.Sublist.refl [],by simp,rfl⟩
    rcases halfChoice with rfl|rfl <;> rfl
  | cons p ps ih =>
    by_cases zero : h=0
    · subst h
      refine ⟨[],?_,rfl,List.nil_sublist _,by simp,rfl⟩
      rcases halfChoice with rfl|rfl <;> rfl
    by_cases small : h≤H
    · let v := p.vertices.take (2*h+1)
      obtain ⟨simple,size,ends,count⟩ := even_prefix p c (same p (by simp)) (by omega) small
      change v.length=2*h+1 at size
      change Simple (fun x y => colour x y=c) v at simple
      change EndpointPart part (preferred c) v at ends
      change (v.filter (fun x => decide (part x=preferred c))).length=h+1 at count
      have number : (h+H-1)/H=1 := by rcases halfChoice with rfl|rfl <;> omega
      refine ⟨[v],by simp [number],by simpa only [List.flatten_singleton,List.length_singleton] using size,?_,?_,?_⟩
      · simpa only [v,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons] using
          (List.take_sublist (2*h+1) p.vertices).trans (List.sublist_append_left _ (ps.map Packet.vertices).flatten)
      · intro q hq
        have equal : q=v := by simpa using hq
        subst q
        exact ⟨by intro empty;simp [empty] at size,simple.2,ends⟩
      · simpa only [List.flatten_singleton,List.length_singleton] using count
    · obtain ⟨tail,tailCount,tailSize,tailSub,tailGood,tailCompatible⟩ := ih
        (fun q hq => same q (List.mem_cons_of_mem p hq)) (h-H) (by simp only [List.length_cons] at enough;rcases halfChoice with rfl|rfl <;> omega)
      obtain ⟨simple,size,ends,count⟩ := even_prefix p c (same p (by simp)) (by rcases halfChoice with rfl|rfl <;> decide) (Nat.le_refl H)
      have full : p.vertices.take (2*H+1)=p.vertices := List.take_of_length_le (by have := p.size;omega)
      rw [full] at simple size ends count
      have number : (h+H-1)/H=tail.length+1 := by rcases halfChoice with rfl|rfl <;> omega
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

#print axioms Erdos556External.EvenPacketPrefix291.truncate
end Erdos556External.EvenPacketPrefix291
