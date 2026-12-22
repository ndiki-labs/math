module
import all C7TrianglePaths
namespace Erdos556External.C7TriangleGap
open C7ThetaTrace C7ThetaRules C7TrianglePaths
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
open scoped Classical
variable {n δ : Nat} {G : Graph n}
structure Tri (G : Graph n) where
  t : Fin 3 ↪ Fin n
  clique : ∀ i j,i≠j→G.Adj (t i) (t j)

def Out (T : Tri G) (x : Fin n) : Prop := ∀ i,T.t i≠x
def Touch (T : Tri G) (i : Fin 3) (x : Fin n) : Prop := Out T x ∧ G.Adj (T.t i) x

theorem ne {x y : Fin n} (h : G.Adj x y) : x≠y := fun e=>G.loopless _ (e ▸ h)
theorem third (i j : Fin 3) : ∃ k : Fin 3,k≠i ∧ k≠j := by
  exact (show ∀ i j : Fin 3,∃ k : Fin 3,k≠i ∧ k≠j by decide +kernel) i j

variable (bd : Floor G δ) {T : Tri G} {i j : Fin 3} {x y : Fin n}
include bd
theorem gap1 (ij : i≠j) (hx : Touch T i x) (hy : Touch T j y) : ¬G.Adj x y := by
  intro xy
  obtain ⟨k,ki,kj⟩ := third i j
  have ac := T.clique j k kj.symm
  have ab := T.clique j i ij.symm
  have cb := T.clique k i ki
  refine path1 bd _ _ _ _ _ ?_ ac ab hy.2 cb hx.2 xy
  simp [ne ac, ne ab, ne cb, hx.1 j,hx.1 k,hx.1 i,hy.1 j,hy.1 k,hy.1 i,ne xy]

theorem gap2 (ij : i≠j) (hx : Touch T i x) (hy : Touch T j y) (xy : x≠y)
    {u : Fin n} (hu : Out T u) (xu : G.Adj x u) : ¬G.Adj y u := by
  intro yu
  obtain ⟨k,ki,kj⟩ := third i j
  have ac := T.clique j k kj.symm
  have ab := T.clique j i ij.symm
  have cb := T.clique k i ki
  refine path2 bd _ _ _ _ _ _ ?_ ac ab hy.2 cb hx.2 xu (G.symmetric yu)
  simp [ne ac, ne ab, ne cb, hx.1 j,hx.1 k,hx.1 i,hy.1 j,hy.1 k,hy.1 i,
    hu j,hu k,hu i,ne xu,(ne yu).symm,xy]

theorem gap3 (ij : i≠j) (hx : Touch T i x) (hy : Touch T j y) (xy : x≠y)
    {u v : Fin n} (hu : Out T u) (hv : Out T v) (xu : G.Adj x u) (yv : G.Adj y v) :
    ¬G.Adj u v := by
  intro uv
  have close := gap1 bd ij hx hy
  have xv : x≠v := fun e=>close (e.symm ▸ G.symmetric yv)
  have uy : u≠y := fun e=>close (e ▸ xu)
  obtain ⟨k,ki,kj⟩ := third i j
  have ac := T.clique j k kj.symm
  have cb := T.clique k i ki
  have ab := T.clique j i ij.symm
  refine path3 bd _ _ _ _ _ _ _ ?_ ac hy.2 cb hx.2 xu uv (G.symmetric yv)
  simp [ne ac, ne ab, ne cb,hx.1 j,hx.1 k,hx.1 i,hy.1 j,hy.1 k,hy.1 i,
    hu j,hu k,hu i,hv j,hv k,hv i,ne xu,(ne yv).symm,xy,xv,uy,ne uv]

theorem gap4 (ij : i≠j) (hx : Touch T i x) (hy : Touch T j y) (xy : x≠y)
    {u v z : Fin n} (hu : Out T u) (hv : Out T v) (hz : Out T z)
    (xu : G.Adj x u) (yv : G.Adj y v) (uz : G.Adj u z) : ¬G.Adj v z := by
  intro vz
  have close := gap1 bd ij hx hy
  have xv : x≠v := fun e=>close (e.symm ▸ G.symmetric yv)
  have uy : u≠y := fun e=>close (e ▸ xu)
  have xz : x≠z := fun e=>gap2 bd ij.symm hy hx xy.symm hv yv (e.symm ▸ G.symmetric vz)
  have zy : z≠y := fun e=>gap2 bd ij hx hy xy hu xu (e ▸ G.symmetric uz)
  have uv : u≠v := fun e=>gap2 bd ij hx hy xy hu xu (e.symm ▸ yv)
  have ab := T.clique j i ij.symm
  refine path4 bd _ _ _ _ _ _ _ ?_ ab hy.2 hx.2 xu uz (G.symmetric vz) (G.symmetric yv)
  simp [ne ab,hx.1 j,hx.1 i,hy.1 j,hy.1 i,hu j,hu i,hv j,hv i,hz j,hz i,
    ne xu,(ne yv).symm,xy,xv,uy,xz,zy,uv,ne uz,(ne vz).symm]

#print axioms gap4
end Erdos556External.C7TriangleGap
