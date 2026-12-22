module
import all SmallStableChain
import all SmallStablePreparation

namespace Erdos556External.SmallStableWeakClass
open Erdos556 CommonNeighbourPools SmallStablePreparation
set_option autoImplicit false

structure Weak {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {A B : List (Fin N)} (P : Prepared (m:=m) colour red green blue A B) where
  W : List (Fin N)
  distinct : W.Nodup
  inside : W⊆P.X
  exactMembers : ∀ x,x∈W ↔ x∈P.X ∧ (neighbours B colour green x).length≤1
  positive : 1≤W.length
  redFreeX : ∀ x∈P.X,∀ y∈P.X,x≠y → colour x y≠red
  singleton : W.length≤1 → P.X.length=2*m+1 ∧ P.Y.length=2*m

theorem recruit {N m : Nat} (seven : 7≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (palette : ∀ c : Fin 3,c=red ∨ c=green ∨ c=blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (roomA : m-1≤A.length) (roomB : m≤B.length)
    (apart : ∀ a∈A,∀ b∈B,a≠b)
    (cut : ∀ a∈A,∀ b∈B,colour a b=green)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (P : Prepared (m:=m) colour red green blue A B) (largeX : 2*m+1≤P.X.length) :
    Nonempty (Weak P) := by
  classical
  have xND := (List.nodup_append.mp P.partitionND).1
  have xOutside : ∀ x∈P.X,x∉A ∧ x∉B := fun x hx => P.reserves.remainingOutside x (P.xInside hx)
  have outsideLeft : ∀ x∈P.X,∀ a∈P.reserves.left,x≠a := by
    intro x hx a ha eq
    exact (xOutside x hx).1 (eq.symm ▸ P.reserves.leftInside ha)
  have noRedX : ∀ x∈P.X,∀ y∈P.X,x≠y → colour x y≠red := by
    intro x hx y hy ne edge
    exact cycleFree (SmallStablePools.close seven colour symmetric red P.reserves.left P.X
      P.reserves.leftND xND P.reserves.leftStock (by omega) P.limitedX P.commonX outsideLeft
      x y (outsideLeft x hx) hy ne (fun z hz=>by have := P.commonX x hx z hz;omega) edge)
  let W := P.X.filter (fun x => decide ((neighbours B colour green x).length≤1))
  let T := DistinctRepresentatives.available P.X W
  have wData : ∀ x,x∈W ↔ x∈P.X ∧ (neighbours B colour green x).length≤1 := by
    intro x;simp [W]
  have tData : ∀ x,x∈T ↔ x∈P.X ∧ x∉W := fun x => DistinctRepresentatives.mem_available x P.X W
  have tInside : T⊆P.X := fun x hx => ((tData x).mp hx).1
  have strong : ∀ x∈T,2≤(neighbours B colour green x).length := by
    intro x hx
    by_cases small : (neighbours B colour green x).length≤1
    · exact False.elim (((tData x).mp hx).2 ((wData x).mpr ⟨tInside hx,small⟩))
    · omega
  have blueClique := CliqueKernelExterior.blue_clique (by omega : 2≤m) colour symmetric red green blue A B T aND bND
    roomA roomB apart cut (fun x hx => xOutside x (tInside hx)) strong
    (fun x hx y hy ne => noRedX x (tInside hx) y (tInside hy) ne)
    (fun x _ y _ _ => palette (colour x y)) cycleFree
  have blueCap := CliqueInsertion.clique_length_lt (by omega : 3≤2*m+1) T (xND.filter _)
    colour blue blueClique cycleFree
  have budget := DistinctRepresentatives.available_budget P.X W xND
  change P.X.length≤T.length+W.length at budget
  exact ⟨{
    W := W
    distinct := xND.filter _
    inside := fun x hx => ((wData x).mp hx).1
    exactMembers := wData
    positive := by omega
    redFreeX := noRedX
    singleton := by intro small;have order := P.order;constructor <;> omega }⟩

#print axioms Erdos556External.SmallStableWeakClass.recruit
end Erdos556External.SmallStableWeakClass

namespace Erdos556External.SmallStableTwoWeak
open Erdos556 CommonNeighbourPools SmallStablePreparation SmallStableWeakClass Erdos556Splices
set_option autoImplicit false

theorem supports_apart {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {A B : List (Fin N)} (P : Prepared (m:=m) colour red green blue A B)
    (u : Fin N) (hu : u∈P.X ∨ u∈P.reserves.left)
    (v : Fin N) (hv : v∈P.Y ∨ v∈P.reserves.right) : u≠v := by
  intro eq
  rcases hu with inX|inLeft
  · rcases hv with inY|inRight
    · exact (List.nodup_append.mp P.partitionND).2.2 u inX v inY eq
    · exact (P.reserves.remainingOutside u (P.xInside inX)).2 (eq.symm ▸ P.reserves.rightInside inRight)
  · rcases hv with inY|inRight
    · exact (P.reserves.remainingOutside v (P.yInside inY)).1 (eq ▸ P.reserves.leftInside inLeft)
    · exact P.reserves.representativesApart u inLeft v inRight eq

private theorem right_outside_y {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {A B : List (Fin N)} (P : Prepared (m:=m) colour red green blue A B)
    (z : Fin N) (hz : z∈P.reserves.right) (y : Fin N) (hy : y∈P.Y) : z≠y := by
  intro eq
  exact (P.reserves.remainingOutside y (P.yInside hy)).2 (eq ▸ P.reserves.rightInside hz)

theorem cross_edge_cycle {N m : Nat} (two : 7≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (large : 2*m+1≤P.X.length)
    (x y w : Fin N) (hx : x∈P.X) (hy : y∈P.Y) (hw : w∈W.W) (fresh : w≠x)
    (edge : colour x y=red) : MonochromaticCycle (2*m+1) colour := by
  have xND := (List.nodup_append.mp P.partitionND).1
  have outsideLeft : ∀ u∈P.X,∀ a∈P.reserves.left,u≠a := by
    intro u hu a ha eq
    exact (P.reserves.remainingOutside u (P.xInside hu)).1 (eq.symm ▸ P.reserves.leftInside ha)
  obtain ⟨p,first,last,support⟩ := CliqueKernelPaths.between (by omega : 2≤m) colour symmetric red P.X P.reserves.left
    xND P.reserves.leftND (by omega) outsideLeft
    (by intro u hu v hv _;have bound := P.commonX u hu v hv;omega)
    x w hx (W.inside hw) (Ne.symm fresh)
  have commonBound := P.weakRight w (W.inside hw) ((W.exactMembers w).mp hw).2 y hy
  obtain ⟨z,hz,_⟩ := ThreeTransitions.chooseFresh (common P.reserves.right colour red w y) []
    (common_distinct _ _ _ _ _ P.reserves.rightND) (by simp;omega)
  have zInfo := (mem_common _ _ _ _ _ _).mp hz
  have edges := common_transition _ _ symmetric _ _ _ _ hz
  let q : OddWindows.Path (fun a b => colour a b=red) 2 := IndexedPaths.ofList [z,y]
    ⟨by simp [right_outside_y P z zInfo.1 y hy],.cons edges.2 (.single y)⟩ rfl
  have qFirst : q.vertex ⟨0,by decide⟩=z := rfl
  have qLast : q.vertex ⟨1,by decide⟩=y := rfl
  have qSupport : ∀ j,q.vertex j∈P.Y ∨ q.vertex j∈P.reserves.right := by
    intro j
    have member : q.vertex j∈[z,y] := List.getElem_mem _
    rcases List.mem_cons.mp member with same|tail
    · exact Or.inr (same.symm ▸ zInfo.1)
    · have same : q.vertex j=y := by simpa using tail
      exact Or.inl (same.symm ▸ hy)
  have exit : colour (p.vertex ⟨(2*m-1)-1,by omega⟩) (q.vertex ⟨0,by decide⟩)=red := by
    have same : (2*m-1)-1=2*m-2 := by omega
    simp only [same,last,qFirst]
    exact edges.1
  have enter : colour (q.vertex ⟨2-1,by decide⟩) (p.vertex ⟨0,by omega⟩)=red := by
    rw [qLast,first]
    exact (symmetric y x).trans edge
  have actual := OddReturn.closePaths colour red (by omega) (by decide) p q
    (fun i j => supports_apart P _ (support i) _ (qSupport j)) exit enter
  have size : (2*m-1)+2=2*m+1 := by omega
  simpa only [size] using actual

theorem no_red_across {N m : Nat} (two : 7≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (large : 2*m+1≤P.X.length) (twoWeak : 2≤W.W.length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ x∈P.X,∀ y∈P.Y,colour x y≠red := by
  intro x hx y hy edge
  obtain ⟨w,hw,fresh⟩ := ThreeTransitions.chooseFresh W.W [x] W.distinct (by simp;omega)
  have different : w≠x := by intro eq;exact fresh (by simp [eq])
  exact cycleFree (cross_edge_cycle two colour symmetric red green blue A B P W large x y w hx hy hw different edge)

theorem edge_inside_y_cycle {N m : Nat} (three : 7≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (large : 2*m+1≤P.X.length) (twoWeak : 2≤W.W.length)
    (y₁ y₂ : Fin N) (hy₁ : y₁∈P.Y) (hy₂ : y₂∈P.Y) (different : y₁≠y₂)
    (edge : colour y₁ y₂=red) : MonochromaticCycle (2*m+1) colour := by
  obtain ⟨w₁,hw₁,_⟩ := ThreeTransitions.chooseFresh W.W [] W.distinct (by simp;omega)
  obtain ⟨w₂,hw₂,fresh⟩ := ThreeTransitions.chooseFresh W.W [w₁] W.distinct (by simp;omega)
  have wDifferent : w₁≠w₂ := by intro eq;exact fresh (by simp [eq])
  have firstBound := P.weakRight w₁ (W.inside hw₁) ((W.exactMembers w₁).mp hw₁).2 y₁ hy₁
  have lastBound := P.weakRight w₂ (W.inside hw₂) ((W.exactMembers w₂).mp hw₂).2 y₂ hy₂
  let choices := fun i : Fin 2 => if i.val=0 then common P.reserves.right colour red w₁ y₁
    else common P.reserves.right colour red w₂ y₂
  have choicesND : ∀ i,(choices i).Nodup := by
    intro i
    dsimp [choices]
    split <;> exact common_distinct _ _ _ _ _ P.reserves.rightND
  have choicesRoom : ∀ i,2≤(choices i).length := by
    intro i
    dsimp [choices]
    split <;> omega
  obtain ⟨chosen,chosenDistinct,chosenIn⟩ := DistinctRepresentatives.select 2 choices choicesND choicesRoom
  let z₀ := chosen ⟨0,by decide⟩
  let z₁ := chosen ⟨1,by decide⟩
  have hz₀ : z₀∈common P.reserves.right colour red w₁ y₁ := by simpa [choices,z₀] using chosenIn ⟨0,by decide⟩
  have hz₁ : z₁∈common P.reserves.right colour red w₂ y₂ := by simpa [choices,z₁] using chosenIn ⟨1,by decide⟩
  have z₀Info := (mem_common _ _ _ _ _ _).mp hz₀
  have z₁Info := (mem_common _ _ _ _ _ _).mp hz₁
  have z₀Edges := common_transition _ _ symmetric _ _ _ _ hz₀
  have z₁Edges := common_transition _ _ symmetric _ _ _ _ hz₁
  have zDifferent : z₁≠z₀ := by
    intro eq
    have impossible := congrArg Fin.val (chosenDistinct eq)
    change (1 : Nat)=0 at impossible
    omega
  have xND := (List.nodup_append.mp P.partitionND).1
  have outsideLeft : ∀ u∈P.X,∀ a∈P.reserves.left,u≠a := by
    intro u hu a ha eq
    exact (P.reserves.remainingOutside u (P.xInside hu)).1 (eq.symm ▸ P.reserves.leftInside ha)
  obtain ⟨p,first,last,support⟩ := CliqueKernelPaths.between (by omega : 2≤m-1) colour symmetric red P.X P.reserves.left
    xND P.reserves.leftND (by omega) outsideLeft
    (by intro u hu v hv _;have bound := P.commonX u hu v hv;omega)
    w₁ w₂ (W.inside hw₁) (W.inside hw₂) wDifferent
  have z₁y₂ := right_outside_y P z₁ z₁Info.1 y₂ hy₂
  have z₁y₁ := right_outside_y P z₁ z₁Info.1 y₁ hy₁
  have z₀y₂ := right_outside_y P z₀ z₀Info.1 y₂ hy₂
  have z₀y₁ := right_outside_y P z₀ z₀Info.1 y₁ hy₁
  let q : OddWindows.Path (fun a b => colour a b=red) 4 := IndexedPaths.ofList [z₁,y₂,y₁,z₀]
    ⟨by simp [z₁y₂,z₁y₁,zDifferent,Ne.symm different,Ne.symm z₀y₂,Ne.symm z₀y₁],
      .cons z₁Edges.2 (.cons ((symmetric y₂ y₁).trans edge) (.cons z₀Info.2.2 (.single z₀)))⟩ rfl
  have qFirst : q.vertex ⟨0,by decide⟩=z₁ := rfl
  have qLast : q.vertex ⟨3,by decide⟩=z₀ := rfl
  have qSupport : ∀ j,q.vertex j∈P.Y ∨ q.vertex j∈P.reserves.right := by
    intro j
    have member : q.vertex j∈[z₁,y₂,y₁,z₀] := List.getElem_mem _
    simp at member
    rcases member with same|same|same|same
    · exact Or.inr (same.symm ▸ z₁Info.1)
    · exact Or.inl (same.symm ▸ hy₂)
    · exact Or.inl (same.symm ▸ hy₁)
    · exact Or.inr (same.symm ▸ z₀Info.1)
  have exit : colour (p.vertex ⟨(2*(m-1)-1)-1,by omega⟩) (q.vertex ⟨0,by decide⟩)=red := by
    have same : (2*(m-1)-1)-1=2*(m-1)-2 := by omega
    simp only [same,last,qFirst]
    exact z₁Edges.1
  have enter : colour (q.vertex ⟨4-1,by decide⟩) (p.vertex ⟨0,by omega⟩)=red := by
    rw [qLast,first]
    exact (symmetric z₀ w₁).trans z₀Edges.1
  have actual := OddReturn.closePaths colour red (by omega) (by decide) p q
    (fun i j => supports_apart P _ (support i) _ (qSupport j)) exit enter
  have size : (2*(m-1)-1)+4=2*m+1 := by omega
  simpa only [size] using actual

theorem no_red_inside_y {N m : Nat} (three : 7≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (large : 2*m+1≤P.X.length) (twoWeak : 2≤W.W.length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ u∈P.Y,∀ v∈P.Y,u≠v → colour u v≠red := by
  intro u hu v hv different edge
  exact cycleFree (edge_inside_y_cycle three colour symmetric red green blue A B P W large twoWeak u v hu hv different edge)

#print axioms Erdos556External.SmallStableTwoWeak.no_red_across
#print axioms Erdos556External.SmallStableTwoWeak.no_red_inside_y
end Erdos556External.SmallStableTwoWeak

