module
import all Erdos556External.BipartiteSixPath

/-! Private R70 necessary common packet path constructor, Christian Hissibini.
Source r85 coupled forest recruitment. Minimum degree h+1 gives a simple
2h-edge bipartite path beginning in either requested part. Induct by two
fresh vertices, banning only vertices of the next part. Retain alternation
and at most h+1 removed vertices per part. The same proof serves six and
eight edges; no graph enumeration or supplied path. Consumer coupled
packet packing -> CoupledOddBand291, still OPEN. No helper admission.
-/
namespace Erdos556External.BipartiteEvenPaths291
open Erdos556 Erdos556Splices
set_option autoImplicit false

theorem from_actual_neighbours {V : Type} (h : Nat) (edge : V → V → Prop)
    (part : V → Bool) (host : List V) (pool : V → List V)
    (distinct : ∀ x∈host,(pool x).Nodup)
    (minimum : ∀ x∈host,h+1≤(pool x).length)
    (actual : ∀ x∈host,∀ y∈pool x,y∈host ∧ edge x y ∧ part y= !(part x))
    (x0 : V) (start : x0∈host) :
    ∃ vertices : List V,Simple edge vertices ∧ vertices.length=2*h+1 ∧ vertices.head?=some x0 ∧
      vertices⊆host ∧ (∀ b,(vertices.filter (fun x => decide (part x=b))).length≤h+1) ∧
      ∀ (i : Nat) (hi : i<vertices.length),
        part vertices[i]=(if i%2=0 then part x0 else !(part x0)) := by
  classical
  have choose (x : V) (hx : x∈host) (banned : List V)
      (small : (banned.filter (fun y => decide (part y= !(part x)))).length<h+1) :
      ∃ y,y∈host ∧ edge x y ∧ part y= !(part x) ∧ y∉banned := by
    obtain ⟨y,hy,fresh⟩:=ThreeTransitions.chooseFresh (pool x)
      (banned.filter (fun y => decide (part y= !(part x)))) (distinct x hx)
      (lt_of_lt_of_le small (minimum x hx))
    obtain ⟨member,adjacent,flips⟩:=actual x hx y hy
    refine ⟨y,member,adjacent,flips,?_⟩
    intro memberBanned
    apply fresh
    exact List.mem_filter.mpr ⟨memberBanned,by simp [flips]⟩
  have build : ∀ k,k≤h → ∃ (xs : List V) (last : V),
      Simple edge xs ∧ xs.length=2*k+1 ∧ xs.head?=some x0 ∧ xs.getLast?=some last ∧
      part last=part x0 ∧ xs⊆host ∧
      (∀ b,(xs.filter (fun x => decide (part x=b))).length≤k+1) ∧
      ∀ (i : Nat) (hi : i<xs.length),
        part xs[i]=(if i%2=0 then part x0 else !(part x0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[x0],x0,⟨by simp,.single x0⟩,rfl,rfl,rfl,rfl,?_,?_,?_⟩
      · intro x hx
        have same : x=x0 := by simpa using hx
        simpa only [same] using start
      · intro b;by_cases same : part x0=b <;> simp [same]
      · intro i hi;have equal : i=0:=by simp only [List.length_cons,List.length_nil] at hi;omega
        subst i;rfl
    | succ k ih =>
      intro bound
      obtain ⟨xs,last,simple,size,first,lastAt,lastPart,inside,loss,alternates⟩:=ih (by omega)
      have lastIn : last∈host := inside (List.mem_of_getLast? lastAt)
      obtain ⟨y,yIn,xy,yPart,yFresh⟩:=choose last lastIn xs (by have b:=loss (!(part last));omega)
      have oneExcluded : ([y].filter (fun z => decide (part z= !(part y)))).length=0 := by
        cases py : part y <;> simp [py]
      obtain ⟨z,zIn,yz,zPart,zFresh⟩:=choose y yIn (xs++[y]) (by
        simp only [List.filter_append,List.length_append,oneExcluded,Nat.add_zero]
        have b:=loss (!(part y));omega)
      have firstApart : Disjoint xs [y] := by
        intro a ha b hb equal
        have same : b=y:=by simpa using hb
        exact yFresh (equal.trans same ▸ ha)
      have middle : Simple edge (xs++[y]) :=
        joinSimple simple ⟨by simp,.single y⟩ lastAt rfl xy firstApart
      have secondApart : Disjoint (xs++[y]) [z] := by
        intro a ha b hb equal
        have same : b=z:=by simpa using hb
        exact zFresh (equal.trans same ▸ ha)
      have endMiddle : (xs++[y]).getLast?=some y := by simp
      have whole : Simple edge (xs++[y,z]) := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          joinSimple middle ⟨by simp,.single z⟩ endMiddle rfl yz secondApart
      have ySide : part y= !(part x0) := by rw [yPart,lastPart]
      have zSide : part z=part x0 := by rw [zPart,ySide,Bool.not_not]
      have pairCount : ∀ b,([y,z].filter (fun x => decide (part x=b))).length=1 := by
        intro b
        cases py : part y <;> cases b <;> simp [py,zPart]
      have newSize : (xs++[y,z]).length=2*(k+1)+1 := by simp only [List.length_append,List.length_cons,List.length_nil];omega
      refine ⟨xs++[y,z],z,whole,newSize,?_,by simp,zSide,?_,?_,?_⟩
      · cases xs with
        | nil => simp at size
        | cons a rest => simpa using first
      · intro x hx
        rcases List.mem_append.mp hx with old|new
        · exact inside old
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
          rcases new with rfl|rfl <;> assumption
      · intro b
        rw [List.filter_append,List.length_append,pairCount]
        have old:=loss b;omega
      · intro i hi
        by_cases old : i<xs.length
        · simpa only [List.getElem_append_left old] using alternates i old
        · have which : i=xs.length ∨ i=xs.length+1 := by simp only [List.length_append,List.length_cons,List.length_nil] at hi;omega
          rcases which with atY|atZ
          · have offset : i-xs.length=0:=by omega
            have value : (xs++[y,z])[i]'hi=y := by
              simp only [List.getElem_append_right (as:=xs) (bs:=[y,z]) (i:=i)
                (h₂:=hi) (Nat.le_of_not_lt old),offset,List.getElem_cons_zero]
            have parity : i%2=1:=by omega
            rw [value,parity];exact ySide
          · have offset : i-xs.length=1:=by omega
            have value : (xs++[y,z])[i]'hi=z := by
              simp only [List.getElem_append_right (as:=xs) (bs:=[y,z]) (i:=i)
                (h₂:=hi) (Nat.le_of_not_lt old),offset,List.getElem_cons_succ,List.getElem_cons_zero]
            have parity : i%2=0:=by omega
            rw [value,parity];exact zSide
  obtain ⟨xs,last,simple,size,first,_,_,inside,loss,alternates⟩:=build h (Nat.le_refl _)
  exact ⟨xs,simple,size,first,inside,loss,alternates⟩

theorem from_edge_surplus {N : Nat} (h : Nat) (G : RamseyC9.Graph N)
    (part : Fin N → Bool) (bipartite : ∀ x y,G.Adj x y → part x≠part y)
    (host : List (Fin N)) (distinct : host.Nodup)
    (surplus : RamseyC9.deletionBudget h host.length<G.edgeCountIn host)
    (preferred : Bool) :
    ∃ (vertices : List (Fin N)) (start : Fin N),
      Simple G.Adj vertices ∧ vertices.length=2*h+1 ∧ vertices.head?=some start ∧
      part start=preferred ∧ vertices⊆host ∧
      (∀ b,(vertices.filter (fun x => decide (part x=b))).length≤h+1) ∧
      ∀ (i : Nat) (hi : i<vertices.length),
        part vertices[i]=(if i%2=0 then preferred else !preferred) := by
  classical
  obtain ⟨core,cd,cs,many,degree⟩:=AcceptedDenseCore.core_from_edge_surplus G h host distinct surplus
  let pool:=fun x=>core.filter (fun y=>decide (G.Adj x y))
  have poolDistinct : ∀ x∈core,(pool x).Nodup:=fun _ _=>cd.filter _
  have poolMinimum : ∀ x∈core,h+1≤(pool x).length := by
    intro x hx
    have d:=degree x hx
    have value : h<(pool x).length:=by simpa [pool,RamseyC9.Graph.degreeIn,List.countP_eq_length_filter] using d
    omega
  have poolActual : ∀ x∈core,∀ y∈pool x,y∈core ∧ G.Adj x y ∧ part y= !(part x) := by
    intro x _ y hy
    have member:=List.mem_filter.mp hy
    have adjacent : G.Adj x y:=of_decide_eq_true member.2
    have different:=bipartite x y adjacent
    refine ⟨member.1,adjacent,?_⟩
    cases hx : part x <;> cases hy : part y <;> simp_all
  let x:=core[0]'(by omega)
  have xIn : x∈core:=List.getElem_mem _
  have startExists : ∃ start∈core,part start=preferred := by
    by_cases correct : part x=preferred
    · exact ⟨x,xIn,correct⟩
    · obtain ⟨y,hy,_⟩:=ThreeTransitions.chooseFresh (pool x) [] (poolDistinct x xIn)
        (by have :=poolMinimum x xIn;simp;omega)
      have data:=poolActual x xIn y hy
      refine ⟨y,data.1,?_⟩
      rw [data.2.2]
      cases hx : part x <;> cases preferred <;> simp_all
  obtain ⟨start,startIn,correct⟩:=startExists
  obtain ⟨vertices,simple,size,first,inside,loss,alternates⟩:=from_actual_neighbours
    h G.Adj part core pool poolDistinct poolMinimum poolActual start startIn
  refine ⟨vertices,start,simple,size,first,correct,fun x hx=>cs (inside hx),loss,?_⟩
  intro i hi
  simpa only [correct] using alternates i hi

#print axioms from_actual_neighbours
#print axioms from_edge_surplus
end Erdos556External.BipartiteEvenPaths291
