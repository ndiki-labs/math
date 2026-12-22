module
import all Erdos556.IndexedPaths
import all Erdos556.PivotInterleaving
import all Erdos556.OddReturn
import Mathlib.Data.List.FinRange
import all Erdos556External.FanPathReturns

/-! Private #556, Christian Hissibini. Next coherent J-closure lot.
Common list geometry for real disjoint forest components, including
singletons and two-vertex paths. Recruitment of components and witnesses
is a separate obligation; these consumers are not progress units. -/
namespace Erdos556External.CompatibleForestCycle
open Erdos556 Erdos556Splices PivotInterleaving
set_option autoImplicit false

theorem monochromatic_of_simple_cycle {N n : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (actual : SimpleCycle (fun x y => colour x y=c) n) : MonochromaticCycle n colour := by
  obtain ⟨vertices,a,b,simple,size,three,first,last,closing⟩ := actual
  let p := IndexedPaths.ofList vertices simple size
  have atFirst := IndexedPaths.ofList_first vertices simple size (by omega) a first
  have atLast := IndexedPaths.ofList_last vertices simple size (by omega) b last
  refine ⟨p.vertex,p.injective,c,?_⟩
  intro i
  by_cases before : i.val+1<n
  · have nextIndex : next i=⟨i.val+1,before⟩ := Fin.ext (Nat.mod_eq_of_lt before)
    rw [nextIndex]
    exact p.step ⟨i.val,by omega⟩
  · have boundary : i.val+1=n := by have := i.isLt;omega
    have nextIndex : next i=⟨0,by omega⟩ := by
      apply Fin.ext
      change (i.val+1)%n=0
      rw [boundary,Nat.mod_self]
    have lastIndex : i=(⟨n-1,by omega⟩ : Fin n) := Fin.ext (by change i.val=n-1;omega)
    have leftValue : p.vertex i=b := by
      exact (congrArg p.vertex lastIndex).trans atLast
    have rightValue : p.vertex (next i)=a := by
      exact (congrArg p.vertex nextIndex).trans atFirst
    calc
      colour (p.vertex i) (p.vertex (next i)) = colour b (p.vertex (next i)) :=
        congrArg (fun x => colour x (p.vertex (next i))) leftValue
      _ = colour b a := congrArg (colour b) rightValue
      _ = c := closing

/-- Actual endpoint edges, rather than a high-pivot surrogate, join all
nonempty component chains. Their individual lengths may be arbitrary. -/
theorem flatten_chain_with_edges {V : Type} {edge : V → V → Prop}
    (chunks : List (List V)) (nonempty : ∀ p∈chunks,p≠[])
    (chains : ∀ p∈chunks,Chain edge p)
    (seams : Chain (fun p q => ∀ x y,p.getLast?=some x → q.head?=some y → edge x y) chunks) :
    Chain edge chunks.flatten := by
  induction chunks with
  | nil => exact .nil
  | cons p ps ih =>
    have pGood := chains p (by simp)
    cases ps with
    | nil => simpa using pGood
    | cons q qs =>
      have tailNE := fun r hr => nonempty r (List.mem_cons_of_mem p hr)
      have tailChains := fun r hr => chains r (List.mem_cons_of_mem p hr)
      have tailGood := ih tailNE tailChains (by cases seams with | cons _ h => exact h)
      have seam : ∀ x y,p.getLast?=some x → q.head?=some y → edge x y := by
        cases seams with | cons h _ => exact h
      let x := p.getLast (nonempty p (by simp))
      let y := q.head (tailNE q (by simp))
      have pLast : p.getLast?=some x := List.getLast?_eq_some_getLast _
      have qFirst : q.head?=some y := List.head?_eq_some_head _
      have tailFirst : (q::qs).flatten.head?=some y := by simp [qFirst]
      exact joinChain pGood tailGood pLast tailFirst (seam x y pLast qFirst)

theorem chain_of_steps {V : Type} {edge : V → V → Prop} (vertices : List V)
    (steps : ∀ (i : Nat) (hi : i+1<vertices.length),edge vertices[i] vertices[i+1]) :
    Chain edge vertices := by
  induction vertices with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .single x
    | cons y ys =>
      exact .cons (steps 0 (by simp))
        (ih (fun i hi => by
          simpa only [Nat.add_assoc,List.getElem_cons_succ] using
            steps (i+1) (by simpa using hi)))

theorem bundled_weave {V : Type} (pivots : List V) (paths : List (List V))
    (size : paths.length=pivots.length) :
    (List.zipWith (fun p w => p++[w]) paths pivots).flatten=(weave pivots paths).flatten := by
  induction pivots generalizing paths with
  | nil =>
    have empty : paths=[] := List.eq_nil_of_length_eq_zero size
    simp [empty,weave]
  | cons w ws ih =>
    cases paths with
    | nil => simp at size
    | cons p ps =>
      have tail : ps.length=ws.length := by simpa using size
      simpa [weave,List.append_assoc] using congrArg (fun rest => p++[w]++rest) (ih ps tail)

theorem flatten_first {V : Type} (p : List V) (ps : List (List V))
    (nonempty : p≠[]) : (p::ps).flatten.head?=p.head? := by
  cases p with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs => simp

theorem flatten_last {V : Type} (chunks : List (List V)) (last : List V)
    (atLast : chunks.getLast?=some last) (nonempty : last≠[]) :
    chunks.flatten.getLast?=last.getLast? := by
  induction chunks with
  | nil => simp at atLast
  | cons p ps ih =>
    cases ps with
    | nil =>
      have same : p=last := by simpa using atLast
      simp [same]
    | cons q qs =>
      have later : (q::qs).getLast?=some last := by simpa using atLast
      have tail := ih later
      change (p++(q::qs).flatten).getLast?=last.getLast?
      rw [List.getLast?_append,tail,List.getLast?_eq_some_getLast nonempty]
      rfl

/-- Close arbitrary actual nonempty components using the real outgoing
witness of each component. Zero-edge and one-edge components are allowed.
This geometric consumer does not recruit the components or the witnesses. -/
theorem cycle_from_components {N w n : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (positive : 0<w) (components : Fin w → List (Fin N))
    (first last : Fin w → Fin N)
    (chains : ∀ i,Chain (fun x y => colour x y=c) (components i))
    (distinct : (List.ofFn components).flatten.Nodup)
    (heads : ∀ i,(components i).head?=some (first i))
    (lasts : ∀ i,(components i).getLast?=some (last i))
    (witness : Fin w → Fin N) (injective : Function.Injective witness)
    (outside : ∀ i x,x∈(List.ofFn components).flatten → witness i≠x)
    (leave : ∀ i,colour (last i) (witness i)=c)
    (enter : ∀ i,colour (witness i) (first (next i))=c)
    (size : (List.ofFn components).flatten.length+w=n) (three : 3≤n) :
    MonochromaticCycle n colour := by
  classical
  let chunks := List.ofFn (fun i => components i++[witness i])
  have memberChunk : ∀ p∈chunks,∃ i,p=components i++[witness i] := by
    intro p hp
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp hp
    exact ⟨i,equal.symm⟩
  have chunkNE : ∀ p∈chunks,p≠[] := by
    intro p hp
    obtain ⟨i,rfl⟩ := memberChunk p hp
    simp
  have chunkChains : ∀ p∈chunks,Chain (fun x y => colour x y=c) p := by
    intro p hp
    obtain ⟨i,rfl⟩ := memberChunk p hp
    exact joinChain (chains i) (.single _) (lasts i) rfl (leave i)
  have seams : Chain (fun p q => ∀ x y,p.getLast?=some x → q.head?=some y → colour x y=c) chunks := by
    apply chain_of_steps
    intro k hk
    have bound : k+1<w := by simpa [chunks] using hk
    let i : Fin w := ⟨k,by omega⟩
    let j : Fin w := ⟨k+1,bound⟩
    have following : next i=j := Fin.ext (Nat.mod_eq_of_lt bound)
    intro x y hx hy
    have leftValue : witness i=x := by
      apply Option.some.inj
      simpa [chunks,i] using hx
    have rightValue : first j=y := by
      apply Option.some.inj
      simpa [chunks,j,List.head?_append,heads] using hy
    simpa only [following,leftValue,rightValue] using enter i
  have same : chunks=List.zipWith (fun p v => p++[v]) (List.ofFn components) (List.ofFn witness) := by
    apply List.ext_getElem
    · simp [chunks]
    · intro i hi hj
      simp [chunks]
  have family : chunks.flatten.Perm (List.ofFn witness++(List.ofFn components).flatten) := by
    rw [same,bundled_weave _ _ (by simp)]
    exact weave_family _ _
  have allDistinct : chunks.flatten.Nodup := by
    apply family.nodup_iff.mpr
    apply List.nodup_append.mpr
    refine ⟨List.nodup_ofFn.mpr injective,distinct,?_⟩
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact outside i b hb
  have atFirst : chunks.flatten.head?=some (first ⟨0,positive⟩) := by
    have chunkHead : chunks.head?=some (components ⟨0,positive⟩++[witness ⟨0,positive⟩]) := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [chunks,positive])]
      simp [chunks]
    cases shape : chunks with
    | nil => simp [shape] at chunkHead
    | cons p ps =>
      have headValue : p=components ⟨0,positive⟩++[witness ⟨0,positive⟩] := by simpa [shape] using chunkHead
      rw [flatten_first p ps (chunkNE p (by simp [shape])),headValue]
      simp only [List.head?_append,heads,Option.some_or]
  have atLast : chunks.flatten.getLast?=some (witness ⟨w-1,by omega⟩) := by
    have chunkLast : chunks.getLast?=some (components ⟨w-1,by omega⟩++[witness ⟨w-1,by omega⟩]) := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by simp [chunks];omega)]
      simp [chunks]
    rw [flatten_last chunks _ chunkLast (by simp)]
    simp
  have closes : colour (witness ⟨w-1,by omega⟩) (first ⟨0,positive⟩)=c := by
    have wraps : next (⟨w-1,by omega⟩ : Fin w)=⟨0,positive⟩ := by
      apply Fin.ext
      change ((w-1)+1)%w=0
      rw [Nat.sub_add_cancel positive,Nat.mod_self]
    simpa only [wraps] using enter ⟨w-1,by omega⟩
  apply monochromatic_of_simple_cycle colour c
  refine ⟨chunks.flatten,first ⟨0,positive⟩,witness ⟨w-1,by omega⟩,
    ⟨allDistinct,flatten_chain_with_edges chunks chunkNE chunkChains seams⟩,?_,three,atFirst,atLast,closes⟩
  have count := family.length_eq
  simp only [List.length_append,List.length_ofFn] at count
  omega

/-- Recruit all cyclic seam witnesses from the full actual W. Each end
misses at most h witnesses, so w+2h<=g supplies distinct representatives
for all w seams. No seam pool, matching, or closed cycle is supplied. -/
theorem cycle_from_endpoint_defects {N w n g h : Nat}
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (positive : 0<w) (components : Fin w → List (Fin N))
    (first last : Fin w → Fin N)
    (chains : ∀ i,Chain (fun x y => colour x y=c) (components i))
    (distinct : (List.ofFn components).flatten.Nodup)
    (heads : ∀ i,(components i).head?=some (first i))
    (lasts : ∀ i,(components i).getLast?=some (last i))
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ j x,x∈(List.ofFn components).flatten → W j≠x)
    (firstDefects : ∀ i,(FanPathReturns.missing colour c W (first i)).length≤h)
    (lastDefects : ∀ i,(FanPathReturns.missing colour c W (last i)).length≤h)
    (room : w+2*h≤g) (size : (List.ofFn components).flatten.length+w=n)
    (three : 3≤n) : MonochromaticCycle n colour := by
  classical
  let choices := fun i : Fin w => DistinctRepresentatives.available (List.finRange g)
    (FanPathReturns.missing colour c W (last i)++FanPathReturns.missing colour c W (first (next i)))
  have choiceDistinct : ∀ i,(choices i).Nodup := fun i => (List.nodup_finRange g).filter _
  have enough : ∀ i,w≤(choices i).length := by
    intro i
    have budget := DistinctRepresentatives.available_budget (List.finRange g)
      (FanPathReturns.missing colour c W (last i)++FanPathReturns.missing colour c W (first (next i)))
      (List.nodup_finRange g)
    change (List.finRange g).length≤(choices i).length+_ at budget
    simp only [List.length_finRange,List.length_append] at budget
    have leftBad := lastDefects i
    have rightBad := firstDefects (next i)
    omega
  obtain ⟨chosen,ci,cm⟩ := DistinctRepresentatives.select w choices choiceDistinct enough
  have good (x : Fin N) (j : Fin g) (away : j∉FanPathReturns.missing colour c W x) :
      colour x (W j)=c := by
    apply Classical.byContradiction
    intro bad
    exact away ((FanPathReturns.mem_missing colour c W x j).mpr bad)
  apply cycle_from_components colour c positive components first last chains distinct heads lasts
    (W ∘ chosen) (wi.comp ci) (fun i x hx => outside (chosen i) x hx) _ _ size three
  · intro i
    have away := (DistinctRepresentatives.mem_available _ _ _).mp (cm i)
    exact good _ _ (fun bad => away.2 (List.mem_append_left _ bad))
  · intro i
    have away := (DistinctRepresentatives.mem_available _ _ _).mp (cm i)
    exact (symmetric _ _).trans (good _ _ (fun bad => away.2 (List.mem_append_right _ bad)))

#print axioms Erdos556External.CompatibleForestCycle.monochromatic_of_simple_cycle
#print axioms Erdos556External.CompatibleForestCycle.cycle_from_components
#print axioms Erdos556External.CompatibleForestCycle.cycle_from_endpoint_defects

/-- List-facing version for the recruited forest, without supplying
any seam witnesses or a cyclic order beyond the actual component list. -/
theorem cycle_from_list {N n g h : Nat}
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (components : List (List (Fin N))) (positive : 0<components.length)
    (chains : ∀ p∈components,Chain (fun x y => colour x y=c) p)
    (nonempty : ∀ p∈components,p≠[]) (distinct : components.flatten.Nodup)
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ j x,x∈components.flatten → W j≠x)
    (defects : ∀ p∈components,∀ x,p.head?=some x ∨ p.getLast?=some x →
      (FanPathReturns.missing colour c W x).length≤h)
    (room : components.length+2*h≤g)
    (size : components.flatten.length+components.length=n) (three : 3≤n) :
    MonochromaticCycle n colour := by
  let indexed := fun i : Fin components.length => components[i.val]
  have member : ∀ i,indexed i∈components := fun i => List.getElem_mem _
  let first := fun i => (indexed i).head (nonempty _ (member i))
  let last := fun i => (indexed i).getLast (nonempty _ (member i))
  have heads : ∀ i,(indexed i).head?=some (first i) := fun i => List.head?_eq_some_head _
  have lasts : ∀ i,(indexed i).getLast?=some (last i) := fun i => List.getLast?_eq_some_getLast _
  have same : List.ofFn indexed=components := List.ofFn_getElem
  apply cycle_from_endpoint_defects colour symmetric c positive indexed first last
    (fun i => chains _ (member i)) (by simpa only [same] using distinct) heads lasts W wi
    (fun j x hx => outside j x (by simpa only [same] using hx))
    (fun i => defects _ (member i) _ (Or.inl (heads i)))
    (fun i => defects _ (member i) _ (Or.inr (lasts i))) room
    (by simpa only [same] using size) three

#print axioms Erdos556External.CompatibleForestCycle.cycle_from_list
end Erdos556External.CompatibleForestCycle
