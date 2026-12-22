module
import all C13Bipartite39ShortReturn
import all C13PathsOnDisjointSets
import all Erdos556External.CliqueKernelPaths

/-! Christian Hissibini, private. The order-39 bipartite block has
one common attachment to the entire exterior clique. -/
namespace Erdos556External.C13Bipartite39CommonAnchor

open RamseyC9 Erdos556Splices ExteriorBlockReduction
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side member)
open C13PathsOnDisjointSets (On)
set_option autoImplicit false

private def path2 {n : Nat} {G : Graph n} {y a z : Fin n} (yz : y≠z)
    (ya : G.Adj y a) (az : G.Adj a z) : G.SimplePath 2 y z := by
  have different {u v : Fin n} (edge : G.Adj u v) : u≠v := fun eq=>G.loopless u (eq.symm ▸ edge)
  let p : Erdos556.OddWindows.Path G.Adj 3 := Erdos556.IndexedPaths.ofList [y,a,z]
    ⟨by simp [different ya,yz,different az],.cons ya (.cons az (.single z))⟩ rfl
  exact ⟨p.vertex,p.injective,rfl,rfl,p.step⟩

private def path4 {n : Nat} {G : Graph n} {y a h b z : Fin n}
    (yz : y≠z) (ab : a≠b) (hy : h≠y) (hz : h≠z) (yb : y≠b) (az : a≠z)
    (ya : G.Adj y a) (ah : G.Adj a h) (hb : G.Adj h b) (bz : G.Adj b z) :
    G.SimplePath 4 y z := by
  have different {u v : Fin n} (edge : G.Adj u v) : u≠v := fun eq=>G.loopless u (eq.symm ▸ edge)
  let p : Erdos556.OddWindows.Path G.Adj 5 := Erdos556.IndexedPaths.ofList [y,a,h,b,z]
    ⟨by simp [different ya,different ah,different hb,different bz,yz,ab,hy.symm,hz,yb,az],
      .cons ya (.cons ah (.cons hb (.cons bz (.single z))))⟩ rfl
  exact ⟨p.vertex,p.injective,rfl,rfl,p.step⟩

theorem common (G : Graph 49) (label : Fin 39 ↪ Fin 49) (stable : StableCap G 20)
    (two : (G.induced label).IsTwoConnected) (bip : (G.induced label).Bipartite)
    (dense : 337≤(G.induced label).edgeCount) (avoid : ¬ContainsExact G 13)
    (one : ∀ x,(∀ i,label i≠x) → ∀ i j,G.Adj x (label i) → G.Adj x (label j) → i=j) :
    ∃ a : Fin 39,∀ x,(∀ i,label i≠x) → G.Adj x (label a) := by
  classical
  let H := G.induced label
  obtain ⟨part,c,left,right,proper,attach,_,clique⟩ :=
    C13Bipartite39Exterior.shape G label stable bip one
  let Z := Finset.univ \ (Finset.univ.map label)
  have outside (x : Fin 49) : x∈Z ↔ ∀ i,label i≠x := by
    simp [Z,Finset.mem_map]
  have zSize : Z.card=10 := by
    unfold Z
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_map]
    simp
  let e (i : Fin Z.card) : Fin 49 := (Z.equivFin.symm i).val
  have eND : Function.Injective e := fun _ _ h=>Z.equivFin.symm.injective (Subtype.ext h)
  have eMem (i : Fin Z.card) : e i∈Z := (Z.equivFin.symm i).property
  let x₀ := e ⟨0,by omega⟩
  have x₀Out : ∀ i,label i≠x₀ := (outside x₀).mp (eMem _)
  obtain ⟨a,ha,base⟩ := attach x₀ x₀Out
  refine ⟨a,?_⟩
  intro x xOut
  obtain ⟨b,hb,linked⟩ := attach x xOut
  by_cases same : a=b
  · rwa [same]
  exfalso
  have xne : x≠x₀ := by
    intro eq
    subst x
    exact same (one x₀ x₀Out a b base linked)
  let xIndex : Fin Z.card := Z.equivFin ⟨x,(outside x).mpr xOut⟩
  let baseIndex : Fin Z.card := ⟨0,by omega⟩
  have atX : e xIndex=x := by simp [e,xIndex]
  have atBase : e baseIndex=x₀ := rfl
  have distinct : xIndex≠baseIndex := fun eq=>xne (atX.symm.trans ((congrArg e eq).trans atBase))
  have bridge (k ell : Nat) (hsum : k+1+ell+1=13) (lPos : 1≤ell) (room : ell+1≤Z.card)
      (Q : H.SimplePath k a b) : False := by
    have complete (i j : Fin Z.card) (ne : i≠j) : G.Adj (e i) (e j) :=
      clique _ _ ((outside _).mp (eMem i)) ((outside _).mp (eMem j)) (fun eq=>ne (eND eq))
    obtain ⟨P,support⟩ := G.clique_paths (length:=ell) e eND complete xIndex baseIndex distinct lPos room
    have live (i : Fin (ell+1)) : ∀ j,label j≠P.vertex i := by
      obtain ⟨z,eq⟩ := support i
      rw [eq]
      exact (outside _).mp (eMem z)
    let inBlock : G.SimplePath k (label a) (label b) :=
      ⟨label ∘ Q.vertex,label.injective.comp Q.injective,congrArg label Q.first,congrArg label Q.last,Q.consecutive⟩
    let p : On G k (label a) (label b) (Set.range label) :=
      ⟨inBlock,fun i=>⟨Q.vertex i,rfl⟩⟩
    let q : On G ell (e xIndex) (e baseIndex) {x | ∀ i,label i≠x} :=
      ⟨P,live⟩
    have disj : Disjoint (Set.range label) {x | ∀ i,label i≠x} := Set.disjoint_left.mpr (by
      rintro z ⟨i,rfl⟩ notIn
      exact notIn i rfl)
    have first : G.Adj (label b) (e xIndex) := atX.symm ▸ G.symmetric linked
    let combined := C13PathsOnDisjointSets.connect p q disj first
    have wrap : G.Adj (e baseIndex) (label a) := atBase.symm ▸ base
    have cycle : ContainsExact G (k+1+ell+1) :=
      ⟨combined.path.vertex,combined.path.injective,G.cycle_embedding_of_closed_path combined.path wrap⟩
    exact avoid (hsum ▸ cycle)
  rcases C13Bipartite39ShortReturn.routes H two dense part c proper left right a b ha hb same with short|long
  · obtain ⟨u,au,ub⟩ := short
    exact bridge 2 9 (by decide) (by decide) (by omega) (path2 same au ub)
  obtain ⟨u,v,h,uv,ha',hb',au,uh,hv,vb⟩ := long
  have opposite : ∀ p q : Bool,(!q)≠p → p=q := by decide +kernel
  have uS : part u=c := opposite _ _ ((member part (!c) a).mp ha ▸ proper a u au)
  have vS : part v=c := opposite _ _ ((member part (!c) b).mp hb ▸ proper b v (H.symmetric vb))
  have different {i j : Fin 39} (hi : part i= !c) (hj : part j=c) : i≠j := by
    intro eq
    rw [eq,hj] at hi
    cases c <;> simp at hi
  exact bridge 4 7 (by decide) (by decide) (by omega)
    (path4 same uv ha' hb' (different ((member part (!c) a).mp ha) vS)
      (different ((member part (!c) b).mp hb) uS).symm au uh hv vb)

#print axioms common
end Erdos556External.C13Bipartite39CommonAnchor
