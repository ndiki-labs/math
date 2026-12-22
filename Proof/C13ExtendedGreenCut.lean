module
import all C13AsymmetricExterior

/-! Christian Hissibini, private. The extended green-independent
side still supports prescribed paths via the clean part of the clique. -/
namespace Erdos556External.C13ExtendedGreenCut

open Erdos556 CommonNeighbourPools DistinctRepresentatives C13NearCliqueCutPaths C13NearCutExterior
set_option autoImplicit false

theorem paths {N : Nat} (colour : EdgeColouring N) (symm : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (L X B : List (Fin N))
    (lND : L.Nodup) (bND : B.Nodup) (roomL : 7≤L.length) (roomB : 6≤B.length)
    (sub : L⊆X) (apart : ∀ x∈X,∀ b∈B,x≠b)
    (cut : ∀ x∈L,∀ y∈B,colour x y=green)
    (greenStock : ∀ x∈X,2≤(neighbours B colour green x).length) :
    Across (RamseyC9.colourGraph colour symm green) X B ∧
      Within (RamseyC9.colourGraph colour symm green) B X := by
  classical
  let G := RamseyC9.colourGraph colour symm green
  have fromSame (k : Nat) (positive : 1≤k) (S : List (Fin N)) (sND : S.Nodup)
      (inside : S⊆L) (sSize : k≤S.length) (bSize : k+1≤B.length)
      (u : Fin N) (hu : u∈B) (v : Fin N) (hv : v∈B) (ne : u≠v) :
      Nonempty (On (k:=2*k) G u v S B) := by
    obtain ⟨p⟩ := C13NearCliqueCutPaths.same_complete (k:=k) G B S bND sND positive bSize sSize
      (fun u hu x hx=>(apart x (sub (inside hx)) u hu).symm)
      (fun u hu x hx=>⟨(apart x (sub (inside hx)) u hu).symm,
        (symm u x).trans (cut x (inside hx) u hu)⟩) hu hv ne
    exact ⟨⟨p.val,fun i=>(p.property i).symm⟩⟩
  constructor
  · intro x hx y hy
    let S := available L [x]
    have budget := available_budget L [x] lND
    have sSize : 5≤S.length := by change L.length≤S.length+1 at budget;omega
    have sND : S.Nodup := lND.filter _
    have inside : S⊆L := fun z hz=>((mem_available z L [x]).mp hz).1
    have freshX : x∉S := fun h=>((mem_available x L [x]).mp h).2 (by simp)
    obtain ⟨v,hv,fresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour green x) [y]
      (bND.filter _) (by have stock := greenStock x hx;simp;omega)
    have vData : v∈B ∧ colour x v=green := by simpa [neighbours] using hv
    have different : y≠v := fun eq=>fresh (by simp [eq])
    obtain ⟨p⟩ := fromSame 5 (by decide) S sND inside sSize roomB y hy v vData.1 different
    let q := On.reverse (C13NearCliqueCutPaths.push p freshX
      (fun xB=>apart x hx x xB rfl)
      (show G.Adj v x from ⟨(apart x hx v vData.1).symm,(symm v x).trans vData.2⟩))
    have keep (z : Fin N) (hz : z∈x::S) : z∈X := by
      rcases List.mem_cons.mp hz with same|rest
      · exact same.symm ▸ hx
      exact sub (inside rest)
    exact ⟨⟨q.val,fun i=>(q.property i).imp (fun h=>keep _ h) id⟩⟩
  intro x hx y hy different
  let S := available L [x,y]
  have budget := available_budget L [x,y] lND
  have sSize : 4≤S.length := by change L.length≤S.length+2 at budget;omega
  have sND : S.Nodup := lND.filter _
  have inside : S⊆L := fun z hz=>((mem_available z L [x,y]).mp hz).1
  have freshX : x∉S := fun h=>((mem_available x L [x,y]).mp h).2 (by simp)
  have freshY : y∉S := fun h=>((mem_available y L [x,y]).mp h).2 (by simp)
  obtain ⟨u,hu,_⟩ := ThreeTransitions.chooseFresh (neighbours B colour green x) []
    (bND.filter _) (by have stock := greenStock x hx;simp;omega)
  obtain ⟨v,hv,vFresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour green y) [u]
    (bND.filter _) (by have stock := greenStock y hy;simp;omega)
  have uData : u∈B ∧ colour x u=green := by simpa [neighbours] using hu
  have vData : v∈B ∧ colour y v=green := by simpa [neighbours] using hv
  have uv : u≠v := fun eq=>vFresh (by simp [eq])
  obtain ⟨p⟩ := fromSame 4 (by decide) S sND inside sSize (by omega) u uData.1 v vData.1 uv
  have stepY : G.Adj v y := ⟨(apart y hy v vData.1).symm,(symm v y).trans vData.2⟩
  have stepX : G.Adj u x := ⟨(apart x hx u uData.1).symm,(symm u x).trans uData.2⟩
  let a := On.reverse (C13NearCliqueCutPaths.push p freshY (fun h=>apart y hy y h rfl) stepY)
  let b := On.reverse (C13NearCliqueCutPaths.push a
    (fun h=>(List.mem_cons.mp h).elim different freshX) (fun h=>apart x hx x h rfl) stepX)
  have keep (z : Fin N) (hz : z∈x::y::S) : z∈X := by
    rcases List.mem_cons.mp hz with same|rest
    · exact same.symm ▸ hx
    rcases List.mem_cons.mp rest with same|rest
    · exact same.symm ▸ hy
    exact sub (inside rest)
  exact ⟨⟨b.val,fun i=>(b.property i).symm.imp id (fun h=>keep _ h)⟩⟩

#print axioms paths
end Erdos556External.C13ExtendedGreenCut
