module
import all Erdos556External.CliqueInsertion
import all Erdos556External.CliqueForestCompletion

/-! Christian Hissibini, private. The two asymmetric kernels have an
actual one-blue-attachment bound into their larger original clique. -/
namespace Erdos556External.C13CliqueBlueAttachmentCaps

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives
set_option autoImplicit false

theorem full_clique {N : Nat} (colour : EdgeColouring N) (symm : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (B : List (Fin N)) (nd : B.Nodup) (size : B.length=12)
    (clique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (avoid : ¬MonochromaticCycle 13 colour) (z : Fin N) (outside : z∉B) :
    (neighbours B colour blue z).length≤1 := by
  by_contra! many
  have cycle := CliqueInsertion.insert_cycle (t:=1) (by decide) B nd (by omega)
    (fun _=>z) (by intro i j _;exact Subsingleton.elim i j)
    (fun _ x hx eq=>outside (eq.symm ▸ hx)) colour symm blue clique (fun _=>by omega)
  exact avoid (by simpa only [size] using cycle)

theorem with_extra {N : Nat} (colour : EdgeColouring N) (symm : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (B : List (Fin N)) (nd : B.Nodup) (size : B.length=11)
    (clique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (avoid : ¬MonochromaticCycle 13 colour)
    (q z : Fin N) (qOut : q∉B) (zOut : z∉B) (qz : q≠z)
    (qBlue : 4≤(neighbours B colour blue q).length) :
    (neighbours B colour blue z).length≤1 := by
  classical
  by_contra! zBlue
  obtain ⟨u,hu,_⟩ := ThreeTransitions.chooseFresh (neighbours B colour blue z) []
    (nd.filter _) (by simp;omega)
  obtain ⟨v,hv,vu⟩ := ThreeTransitions.chooseFresh (neighbours B colour blue z) [u]
    (nd.filter _) (by simp;omega)
  obtain ⟨a,ha,aFresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour blue q) [u,v]
    (nd.filter _) (by simp;omega)
  obtain ⟨b,hb,bFresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour blue q) [u,v,a]
    (nd.filter _) (by simp;omega)
  have uData : u∈B ∧ colour z u=blue := by simpa [neighbours] using hu
  have vData : v∈B ∧ colour z v=blue := by simpa [neighbours] using hv
  have aData : a∈B ∧ colour q a=blue := by simpa [neighbours] using ha
  have bData : b∈B ∧ colour q b=blue := by simpa [neighbours] using hb
  have uV : u≠v := fun eq=>vu (by simp [eq])
  have uA : u≠a := fun eq=>aFresh (by simp [eq])
  have vA : v≠a := fun eq=>aFresh (by simp [eq])
  have uB : u≠b := fun eq=>bFresh (by simp [eq])
  have vB : v≠b := fun eq=>bFresh (by simp [eq])
  have aB : a≠b := fun eq=>bFresh (by simp [eq])
  let rest := (available B [u,v,a,b]).take 7
  have budget := available_budget B [u,v,a,b] nd
  have availableSize : 7≤(available B [u,v,a,b]).length := by simp at budget;omega
  have restSize : rest.length=7 := by simp [rest,Nat.min_eq_left availableSize]
  have restND : rest.Nodup := (nd.filter _).take
  have restData (x : Fin N) (hx : x∈rest) : x∈B ∧ x∉[u,v,a,b] :=
    (mem_available x B [u,v,a,b]).mp (List.mem_of_mem_take hx)
  let chunks := [u,z,v]::[a,q,b]::rest.map (fun x=>[x])
  have restFlat (R : List (Fin N)) : (R.map (fun x=>[x])).flatten=R := by
    induction R with
    | nil => rfl
    | cons x tail ih => simpa only [List.map_cons,List.flatten_cons,List.singleton_append] using congrArg (List.cons x) ih
  have flatten : chunks.flatten=[u,z,v,a,q,b]++rest := by simp [chunks,restFlat]
  have seedND : ([u,z,v,a,q,b] : List (Fin N)).Nodup := by
    have zAway (x : Fin N) (hx : x∈B) : z≠x := fun eq=>zOut (eq.symm ▸ hx)
    have qAway (x : Fin N) (hx : x∈B) : q≠x := fun eq=>qOut (eq.symm ▸ hx)
    simp [uV,uA,vA,uB,vB,aB,qz.symm,(zAway u uData.1).symm,
      zAway v vData.1,zAway a aData.1,zAway b bData.1,
      (qAway u uData.1).symm,(qAway v vData.1).symm,(qAway a aData.1).symm,qAway b bData.1]
  have allND : chunks.flatten.Nodup := by
    rw [flatten,List.nodup_append]
    refine ⟨seedND,restND,?_⟩
    intro x hx y hy eq
    subst y
    have data := restData x hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h
    · exact data.2 (by simp [h])
    · exact zOut (h ▸ data.1)
    · exact data.2 (by simp [h])
    · exact data.2 (by simp [h])
    · exact qOut (h ▸ data.1)
    exact data.2 (by simp [h])
  have chainOne : Chain (fun x y=>colour x y=blue) [u,z,v] :=
    .cons ((symm u z).trans uData.2) (.cons vData.2 (.single v))
  have chainTwo : Chain (fun x y=>colour x y=blue) [a,q,b] :=
    .cons ((symm a q).trans aData.2) (.cons bData.2 (.single b))
  have chunk (C : List (Fin N)) (h : C∈chunks) :
      C=[u,z,v] ∨ C=[a,q,b] ∨ ∃ x∈rest,C=[x] := by
    change C∈[u,z,v]::[a,q,b]::rest.map (fun x=>[x]) at h
    simpa [List.mem_map,eq_comm] using h
  have total : chunks.flatten.length=13 := by rw [flatten];simp [restSize]
  apply avoid
  rw [←total]
  apply CliqueForestCompletion.cycle_from_actual_components colour blue B clique chunks
  · intro C h
    rcases chunk C h with rfl|rfl|⟨x,_,rfl⟩ <;> simp
  · intro C h
    rcases chunk C h with rfl|rfl|⟨x,_,rfl⟩
    · exact chainOne
    · exact chainTwo
    exact .single x
  · exact allND
  · intro C h x endPoint
    rcases chunk C h with rfl|rfl|⟨w,hw,rfl⟩
    · have e : u=x ∨ v=x := by simpa using endPoint
      exact e.elim (fun e=>e ▸ uData.1) (fun e=>e ▸ vData.1)
    · have e : a=x ∨ b=x := by simpa using endPoint
      exact e.elim (fun e=>e ▸ aData.1) (fun e=>e ▸ bData.1)
    have e : w=x := by simpa using endPoint
    exact e ▸ (restData w hw).1
  · omega

#print axioms full_clique
#print axioms with_extra
end Erdos556External.C13CliqueBlueAttachmentCaps
