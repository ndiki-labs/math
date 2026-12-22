module
import all Erdos556External.CompleteCutPaths

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-NOYAUX-7M-4: the case in which P,Q have the colour opposite
to R. The actual nuclei and three clean witnesses are supplied.
The low-defect condition is to be recruited from forbidden cross returns,
not assumed by the intended consumer. WIP, not admitted.
-/
namespace Erdos556External.OppositeNucleiBridge
open RamseyC9 ExteriorBlockReduction CompleteCutPaths
set_option autoImplicit false

private theorem snoc_members {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (v : Fin N) (fresh : ∀ i,P.vertex i≠v)
    (edge : G.Adj b v) (i : Fin (d+2)) :
    (P.snoc v fresh edge).vertex i=v ∨
      ∃ j,(P.snoc v fresh edge).vertex i=P.vertex j := by
  induction i using Fin.lastCases with
  | last => exact Or.inl (P.snoc v fresh edge).last
  | cast i =>
    apply Or.inr
    refine ⟨i,?_⟩
    change Fin.lastCases v P.vertex i.castSucc=P.vertex i
    exact Fin.lastCases_castSucc i

private theorem clique_ear {N m l : Nat} (G : Graph N)
    (positive : 0<l) (short : l<m)
    (R : Fin m → Fin N) (injective : Function.Injective R)
    (clique : ∀ i j,i≠j → G.Adj (R i) (R j))
    (x y : Fin N) (different : x≠y)
    (outside : ∀ i,R i≠x ∧ R i≠y)
    (attachX : ∀ i,G.Adj x (R i)) (attachY : ∀ i,G.Adj y (R i)) :
    ∃ ear : G.SimplePath (l+2) y x,
      ∀ i,(∃ j,ear.vertex i=R j) ∨ ear.vertex i=x ∨ ear.vertex i=y := by
  let zero : Fin m := ⟨0,by omega⟩
  let one : Fin m := ⟨1,by omega⟩
  obtain ⟨path,inside⟩ := G.clique_paths (length:=l) R injective clique zero one
    (by intro equal;have := congrArg Fin.val equal;change 0=1 at this;omega) positive short
  have freshY : ∀ i,path.vertex i≠y := by
    intro i equal
    obtain ⟨j,location⟩ := inside i
    exact (outside j).2 (location.symm.trans equal)
  let first := path.snoc y freshY (G.symmetric (attachY one))
  have firstWithin (i) : (∃ j,first.vertex i=R j) ∨ first.vertex i=y := by
    rcases snoc_members path y freshY (G.symmetric (attachY one)) i with atY | ⟨j,location⟩
    · exact Or.inr atY
    · obtain ⟨k,atR⟩ := inside j
      exact Or.inl ⟨k,location.trans atR⟩
  have freshX : ∀ i,first.reverse.vertex i≠x := by
    intro i equal
    change first.vertex i.rev=x at equal
    rcases firstWithin i.rev with ⟨j,atR⟩ | atY
    · exact (outside j).1 (atR.symm.trans equal)
    · exact different (equal.symm.trans atY)
  let ear := first.reverse.snoc x freshX (G.symmetric (attachX zero))
  refine ⟨ear,?_⟩
  intro i
  rcases snoc_members first.reverse x freshX (G.symmetric (attachX zero)) i with atX | ⟨j,location⟩
  · exact Or.inr (Or.inl atX)
  · rcases firstWithin j.rev with ⟨k,atR⟩ | atY
    · exact Or.inl ⟨k,location.trans atR⟩
    · exact Or.inr (Or.inr (location.trans atY))

private theorem close_cut_return {N m d : Nat} (six : 6≤m) (G : Graph N)
    (R : Fin m → Fin N) (injective : Function.Injective R)
    (clique : ∀ i j,i≠j → G.Adj (R i) (R j))
    (u v : Fin N) (path : G.SimplePath d u v) (range : d+1=m ∨ d+1=m+1)
    (apart : ∀ i j,path.vertex i≠R j)
    (x y : Fin N) (different : x≠y)
    (pathAway : ∀ i,path.vertex i≠x ∧ path.vertex i≠y)
    (rAway : ∀ i,R i≠x ∧ R i≠y)
    (attachX : ∀ i,G.Adj x (R i)) (attachY : ∀ i,G.Adj y (R i))
    (first : G.Adj u x) (last : G.Adj v y) :
    ContainsExact G (2*m+1) := by
  let l := 2*m-d-3
  have positive : 0<l := by rcases range with h | h <;> dsimp only [l] <;> omega
  have short : l<m := by rcases range with h | h <;> dsimp only [l] <;> omega
  obtain ⟨ear,earWithin⟩ := clique_ear G positive short R injective clique x y different rAway attachX attachY
  have uAwayR (j) : u≠R j := by rw [←path.first];exact apart _ j
  have uAwayX : u≠x := by rw [←path.first];exact (pathAway _).1
  have uAwayY : u≠y := by rw [←path.first];exact (pathAway _).2
  have freshU : ∀ i,ear.vertex i≠u := by
    intro i equal
    rcases earWithin i with ⟨j,atR⟩ | atX | atY
    · exact uAwayR j (equal.symm.trans atR)
    · exact uAwayX (equal.symm.trans atX)
    · exact uAwayY (equal.symm.trans atY)
  let left := path.snoc y (fun i => (pathAway i).2) last
  let right := ear.snoc u freshU (G.symmetric first)
  have leftNotY (i) (before : i.val<d+1) : left.vertex i≠y := by
    intro equal
    have impossible := congrArg Fin.val (left.injective (equal.trans left.last.symm))
    change i.val=d+1 at impossible
    omega
  have rightNotU (i) (before : i.val<l+3) : right.vertex i≠u := by
    intro equal
    have impossible := congrArg Fin.val (right.injective (equal.trans right.last.symm))
    change i.val=l+3 at impossible
    omega
  have separate : ∀ i j,i.val<d+1 → j.val<l+3 → left.vertex i≠right.vertex j := by
    intro i j beforeI beforeJ equal
    rcases snoc_members path y (fun i => (pathAway i).2) last i with atY | ⟨k,atPath⟩
    · exact leftNotY i beforeI atY
    · rcases snoc_members ear u freshU (G.symmetric first) j with atU | ⟨h,atEar⟩
      · exact rightNotU j beforeJ atU
      · have meets : path.vertex k=ear.vertex h := atPath.symm.trans (equal.trans atEar)
        rcases earWithin h with ⟨r,atR⟩ | atX | atY
        · exact apart k r (meets.trans atR)
        · exact (pathAway k).1 (meets.trans atX)
        · exact (pathAway k).2 (meets.trans atY)
  have cycle := G.cycle_of_two_paths left right (by omega) (by omega) separate
  have length : (d+1)+(l+3)=2*m+1 := by rcases range with h | h <;> dsimp only [l] <;> omega
  rw [length] at cycle
  exact cycle

theorem cycle_from_opposite_nuclei_and_three_witnesses {N m : Nat} (six : 6≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (P : Fin (m-1) → Fin N) (Q R : Fin m → Fin N) (W : Fin 3 → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (rDistinct : Function.Injective R) (wDistinct : Function.Injective W)
    (pQ : ∀ i j,P i≠Q j) (pR : ∀ i j,P i≠R j) (qR : ∀ i j,Q i≠R j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=green)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=green)
    (rClique : ∀ i j,i≠j → colour (R i) (R j)=red)
    (cut : ∀ i j,colour (P i) (Q j)=red)
    (outside : ∀ i,(∀ j,P j≠W i) ∧ (∀ j,Q j≠W i) ∧ (∀ j,R j≠W i))
    (rComplete : ∀ i j,colour (W i) (R j)=red)
    (palette : ∀ i u,InCut P Q u → colour (W i) u=red ∨ colour (W i) u=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  let G := colourGraph colour symmetric red
  have wAway (i) (u) (inside : InCut P Q u) : u≠W i := by
    rcases inside with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact atP ▸ (outside i).1 j
    · exact atQ ▸ (outside i).2.1 j
  have poolApartR (u) (inside : InCut P Q u) (j) : u≠R j := by
    rcases inside with ⟨i,atP⟩ | ⟨i,atQ⟩
    · exact atP ▸ pR i j
    · exact atQ ▸ qR i j
  let edge := fun i : Fin 3 => fun u : Fin N => InCut P Q u ∧ colour (W i) u=red
  have incident : ∀ i u j v,edge i u → edge j v → i=j ∨ u=v := by
    intro i u j v first last
    by_cases sameW : i=j
    · exact Or.inl sameW
    by_cases sameEnd : u=v
    · exact Or.inr sameEnd
    obtain ⟨d,path,range,inside⟩ := path_between_actual_cut_vertices six G P Q
      pDistinct qDistinct pQ (fun i j => ⟨pQ i j,cut i j⟩) u v first.1 last.1 sameEnd
    have closed := close_cut_return six G R rDistinct
      (fun i j different => ⟨fun equal => different (rDistinct equal),rClique i j different⟩)
      u v path range (fun k h => poolApartR _ (inside k) h)
      (W i) (W j) (fun equal => sameW (wDistinct equal))
      (fun k => ⟨wAway i _ (inside k),wAway j _ (inside k)⟩)
      (fun h => ⟨(outside i).2.2 h,(outside j).2.2 h⟩)
      (fun h => ⟨Ne.symm ((outside i).2.2 h),rComplete i h⟩)
      (fun h => ⟨Ne.symm ((outside j).2.2 h),rComplete j h⟩)
      ⟨wAway i u first.1,(symmetric u (W i)).trans first.2⟩
      ⟨wAway j v last.1,(symmetric v (W j)).trans last.2⟩
    obtain ⟨vertices,distinct,edges⟩ := closed
    exact False.elim (cycleFree ⟨vertices,distinct,red,fun k => (edges k).2⟩)
  have close (a b : Fin 3) (different : a≠b)
      (fewRed : ∀ i,i=a ∨ i=b → ∀ u v,InCut P Q u → InCut P Q v →
        colour (W i) u=red → colour (W i) v=red → u=v) :
      Erdos556.MonochromaticCycle (2*m+1) colour := by
    apply NucleusWitnessCycle.cycle_from_real_cliques_and_almost_complete_witnesses
      (by omega) colour symmetric green P Q pDistinct qDistinct pQ pClique qClique
      (W a) (W b) (fun equal => different (wDistinct equal))
      (fun i => ⟨(outside a).1 i,(outside b).1 i⟩)
      (fun i => ⟨(outside a).2.1 i,(outside b).2.1 i⟩)
    intro w which u v uIn vIn uBad vBad
    rcases which with atA | atB
    · subst w
      have uRed : colour (W a) u=red := (palette a u uIn).resolve_right uBad
      have vRed : colour (W a) v=red := (palette a v vIn).resolve_right vBad
      exact fewRed a (Or.inl rfl) u v uIn vIn uRed vRed
    · subst w
      have uRed : colour (W b) u=red := (palette b u uIn).resolve_right uBad
      have vRed : colour (W b) v=red := (palette b v vIn).resolve_right vBad
      exact fewRed b (Or.inr rfl) u v uIn vIn uRed vRed
  rcases star_of_incident (edge:=edge) (0 : Fin 3) incident with ⟨center,star⟩ | ⟨center,star⟩
  · obtain ⟨pick,distinct,fresh⟩ := choose_indices (s:=2) [center] (by simp)
    apply cycleFree
    apply close (pick 0) (pick 1) (by
      intro equal
      have impossible := congrArg Fin.val (distinct equal)
      change 0=1 at impossible
      omega)
    intro i which u v uIn _ uRed _
    have notCenter : i≠center := by
      rcases which with first | second
      · subst i;simpa using fresh 0
      · subst i;simpa using fresh 1
    exact False.elim (notCenter (star i u ⟨uIn,uRed⟩))
  · apply cycleFree
    apply close 0 1 (by decide)
    intro i _ u v uIn vIn uRed vRed
    exact (star i u ⟨uIn,uRed⟩).trans (star i v ⟨vIn,vRed⟩).symm

#check cycle_from_opposite_nuclei_and_three_witnesses
#print axioms cycle_from_opposite_nuclei_and_three_witnesses
end Erdos556External.OppositeNucleiBridge
