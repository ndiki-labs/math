module
import all Erdos556External.CrossMarkedBridgeCycle
import all Erdos556External.SameMarkedBridgeCycle

/-! Private #556, Christian Hissibini.
r85 bridge concentration on two real internally strong blocks. All
four locations of the two marked witnesses are treated. The remaining
blocks are constructed by removing at most three actual witnesses.
Recruiting the frame and treating very small blocks remain upstream.
-/
namespace Erdos556External.BridgeConcentration

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives BridgeOrders

structure Frame (N m : Nat) where
  vertices : List (Fin N)
  A : List (Fin N)
  B : List (Fin N)
  verticesDistinct : vertices.Nodup
  aDistinct : A.Nodup
  bDistinct : B.Nodup
  apart : Disjoint A B
  size : A.length+B.length=m
  aFour : 4 ≤ A.length
  bFour : 4 ≤ B.length
  colour : EdgeColouring N
  symmetric : ∀ x y,colour x y=colour y x
  c : Fin 3
  outside : ∀ w ∈ A++B,∀ x ∈ vertices,w ≠ x
  internalDegree : ∀ w z,Internal A B w z → m+1 ≤ (common vertices colour c w z).length
  a : Fin N
  b : Fin N
  u : Fin N
  v : Fin N
  aIn : a ∈ vertices
  bIn : b ∈ vertices
  marksDifferent : a ≠ b
  parityEdge : colour a b=c
  uIn : u ∈ A++B
  vIn : v ∈ A++B
  uv : u ≠ v
  exit : colour b u=c
  enter : colour v a=c

theorem Frame.positive {N m : Nat} (f : Frame N m) : 0 < m := by
  have a := f.aFour
  have b := f.bFour
  have size := f.size
  omega

def Frame.swap {N m : Nat} (f : Frame N m) : Frame N m where
  vertices := f.vertices
  A := f.B
  B := f.A
  verticesDistinct := f.verticesDistinct
  aDistinct := f.bDistinct
  bDistinct := f.aDistinct
  apart := fun x hx y hy => (f.apart y hy x hx).symm
  size := by have size := f.size; omega
  aFour := f.bFour
  bFour := f.aFour
  colour := f.colour
  symmetric := f.symmetric
  c := f.c
  outside := by
    intro w hw x hx
    apply f.outside w ?_ x hx
    simpa only [List.mem_append,or_comm] using hw
  internalDegree := by
    intro w z hz
    apply f.internalDegree w z
    exact ⟨hz.1,hz.2.symm⟩
  a := f.a
  b := f.b
  u := f.u
  v := f.v
  aIn := f.aIn
  bIn := f.bIn
  marksDifferent := f.marksDifferent
  parityEdge := f.parityEdge
  uIn := by simpa only [List.mem_append,or_comm] using f.uIn
  vIn := by simpa only [List.mem_append,or_comm] using f.vIn
  uv := f.uv
  exit := f.exit
  enter := f.enter

def Outcome {N m : Nat} (f : Frame N m) (P Q : List (Fin N)) : Prop :=
  P.Nodup ∧ Q.Nodup ∧ P ⊆ f.A ∧ Q ⊆ f.B ∧
    f.A.length+f.B.length ≤ P.length+Q.length+3 ∧
    ∀ x ∈ P,∀ y ∈ Q,(common f.vertices f.colour f.c x y).length ≤ 3

theorem concentrate_left {N m : Nat} (f : Frame N m) (uIn : f.u ∈ f.A) (vIn : f.v ∈ f.A)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) f.colour) :
    ∃ P Q,Outcome f P Q := by
  classical
  have noMatching := SameMarkedBridgeCycle.no_matching_of_two_bridges f.positive f.vertices f.A f.B
    f.verticesDistinct f.aDistinct f.bDistinct f.apart f.size f.aFour (by have bound := f.bFour; omega)
    f.colour f.symmetric f.c f.outside f.internalDegree f.a f.b f.u f.v f.aIn f.bIn
    f.marksDifferent f.parityEdge uIn vIn f.uv f.exit f.enter cycleFree
  let edge := fun x y => x ∈ f.A ∧ x ≠ f.u ∧ x ≠ f.v ∧ y ∈ f.B ∧
    4 ≤ (common f.vertices f.colour f.c x y).length
  have matching : ∀ x y w z,edge x y → edge w z → x=w ∨ y=z := by
    intro x y w z xy wz
    rcases xy with ⟨hx,xu,xv,hy,largeXY⟩
    rcases wz with ⟨hw,wu,wv,hz,largeWZ⟩
    exact noMatching x hx xu xv y hy w hw wu wv z hz largeXY largeWZ
  obtain ⟨leftBan,rightBan,few,covers⟩ := CutStarCleaning.one_vertex_cover edge matching
  let P := available f.A ([f.u,f.v]++leftBan)
  let Q := available f.B rightBan
  have pMember : ∀ x,x ∈ P ↔ x ∈ f.A ∧ x ∉ [f.u,f.v]++leftBan := fun x => mem_available x _ _
  have qMember : ∀ y,y ∈ Q ↔ y ∈ f.B ∧ y ∉ rightBan := fun y => mem_available y _ _
  have pBudget := available_budget f.A ([f.u,f.v]++leftBan) f.aDistinct
  have qBudget := available_budget f.B rightBan f.bDistinct
  change f.A.length ≤ P.length+([f.u,f.v]++leftBan).length at pBudget
  change f.B.length ≤ Q.length+rightBan.length at qBudget
  simp only [List.length_append,List.length_cons,List.length_nil] at pBudget
  refine ⟨P,Q,f.aDistinct.filter _,f.bDistinct.filter _,
    (fun _ hx => ((pMember _).mp hx).1),(fun _ hy => ((qMember _).mp hy).1),by omega,?_⟩
  intro x hx y hy
  have xp := (pMember x).mp hx
  have yq := (qMember y).mp hy
  have xu : x ≠ f.u := fun equal => xp.2 (by simp [equal])
  have xv : x ≠ f.v := fun equal => xp.2 (by simp [equal])
  apply Nat.le_of_not_lt
  intro large
  rcases covers x y ⟨xp.1,xu,xv,yq.1,by omega⟩ with left | right
  · exact xp.2 (List.mem_append_right _ left)
  · exact yq.2 right

theorem concentrate_cross {N m : Nat} (f : Frame N m) (uIn : f.u ∈ f.A) (vIn : f.v ∈ f.B)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) f.colour) :
    ∃ P Q,Outcome f P Q := by
  classical
  have bound := CrossMarkedBridgeCycle.cross_bridges_at_most_two f.positive f.vertices f.A f.B
    f.verticesDistinct f.aDistinct f.bDistinct f.apart f.size
    (by have size := f.aFour; omega) (by have size := f.bFour; omega)
    f.colour f.symmetric f.c f.outside f.internalDegree f.a f.b f.u f.v f.aIn f.bIn
    f.marksDifferent f.parityEdge uIn vIn f.exit f.enter cycleFree
  let P := available f.A [f.u]
  let Q := available f.B [f.v]
  have pBudget := available_budget f.A [f.u] f.aDistinct
  have qBudget := available_budget f.B [f.v] f.bDistinct
  change f.A.length ≤ P.length+[f.u].length at pBudget
  change f.B.length ≤ Q.length+[f.v].length at qBudget
  simp only [List.length_cons,List.length_nil] at pBudget qBudget
  refine ⟨P,Q,f.aDistinct.filter _,f.bDistinct.filter _,
    (fun _ hx => ((mem_available _ _ _).mp hx).1),(fun _ hy => ((mem_available _ _ _).mp hy).1),by omega,?_⟩
  intro x hx y hy
  have xp := (mem_available x f.A [f.u]).mp hx
  have yq := (mem_available y f.B [f.v]).mp hy
  have xu : x ≠ f.u := by simpa using xp.2
  have yv : y ≠ f.v := by simpa using yq.2
  have small := bound x xp.1 xu y yq.1 yv
  omega

theorem swap_outcome {N m : Nat} (f : Frame N m) (P Q : List (Fin N))
    (outcome : Outcome f.swap P Q) : Outcome f Q P := by
  rcases outcome with ⟨pd,qd,ps,qs,budget,rare⟩
  refine ⟨qd,pd,qs,ps,?_,?_⟩
  · change f.B.length+f.A.length ≤ P.length+Q.length+3 at budget
    omega
  · intro x hx y hy
    have small := rare y hy x hx
    change (common f.vertices f.colour f.c y x).length ≤ 3 at small
    simpa only [common,Bool.and_comm] using small

theorem concentrate {N m : Nat} (f : Frame N m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) f.colour) :
    ∃ P Q,Outcome f P Q := by
  rcases List.mem_append.mp f.uIn with uLeft | uRight
  · rcases List.mem_append.mp f.vIn with vLeft | vRight
    · exact concentrate_left f uLeft vLeft cycleFree
    · exact concentrate_cross f uLeft vRight cycleFree
  · rcases List.mem_append.mp f.vIn with vLeft | vRight
    · obtain ⟨P,Q,outcome⟩ := concentrate_cross f.swap uRight vLeft cycleFree
      exact ⟨Q,P,swap_outcome f P Q outcome⟩
    · obtain ⟨P,Q,outcome⟩ := concentrate_left f.swap uRight vRight cycleFree
      exact ⟨Q,P,swap_outcome f P Q outcome⟩

#check Frame.positive
#print axioms Frame.positive
#check concentrate_left
#print axioms concentrate_left
#check concentrate_cross
#print axioms concentrate_cross
#check swap_outcome
#print axioms swap_outcome
#check concentrate
#print axioms concentrate

end Erdos556External.BridgeConcentration
