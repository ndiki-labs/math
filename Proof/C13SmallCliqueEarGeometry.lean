module
public meta import Lean.PrivateName
import all C13SmallCliqueLongReturns
import all C13SixDensePathShortcuts

/-! Christian Hissibini, private. Use the actual shortest exterior
return to constrain chord positions and every exterior attachment row. -/
namespace Erdos556External.C13SmallCliqueEarGeometry

open RamseyC12 C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget (cliqueSet in_clique)
open C12ShortCircumference (relation)
open C13SmallCliqueMarkedBlocks (clique threshold)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384

macro "smallDetour%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixDensePathShortcuts
    `Erdos556External.C13SixDensePathShortcuts.detour))

variable {n : Nat} {a : Fin 3} {G : Graph n} {f : Fin (clique a) ↪ Fin n}

noncomputable def slots (M : Shortest G f (threshold a)) (z : Fin n) : Finset Nat :=
  ((Finset.univ : Finset (Fin (M.length+1))).filter
    (fun i=>G.adj z (M.route.path.vertex i)=true)).image Fin.val

theorem witnessed (M : Shortest G f (threshold a)) (z : Fin n) (q : Nat) :
    q∈slots M z ↔ ∃ i : Fin (M.length+1),i.val=q ∧ G.adj z (M.route.path.vertex i)=true := by
  classical
  simp [slots,Finset.mem_image,Finset.mem_filter,and_comm]

theorem chord (M : Shortest G f (threshold a)) {i j : Fin (M.length+1)} (gap : i.val+2≤j.val)
    (edge : G.adj (M.route.path.vertex i) (M.route.path.vertex j)=true) :
    i.val+(M.length-j.val)≤threshold a-2 := by
  by_contra! excessive
  have enough : 2≤threshold a := by have := a.isLt;unfold threshold C13SmallCliqueMarkedBlocks.base;omega
  exact C13CliqueRestrictedEar.chord M i j gap (by omega) edge

theorem separated (M : Shortest G f (threshold a)) {z : Fin n} (out : z∉Set.range f)
    (fresh : z∉Set.range M.route.path.vertex) {p q : Nat}
    (hp : p∈slots M z) (hq : q∈slots M z) (gap : p+3≤q) :
    M.length+3-threshold a≤q-p := by
  classical
  obtain ⟨i,rfl,zi⟩ := (witnessed M z p).mp hp
  obtain ⟨j,rfl,zj⟩ := (witnessed M z q).mp hq
  by_contra! small
  let S := (cliqueSet f)ᶜ
  have outside {v : Fin n} : v∈S ↔ v∉Set.range f := by
    simp only [S,Finset.mem_compl,in_clique]
  let P : On (relation G) M.length M.route.x M.route.y (↑S : Set (Fin n)) :=
    ⟨M.route.path,fun i=>outside.mpr (M.route.exterior i)⟩
  obtain ⟨R⟩ := (smallDetour%) P (i:=i) (j:=j) (by omega) (outside.mpr out) fresh ((G.symm _ _).trans zi) zj
  have fit : threshold a ≤ i.val+1+1+(M.length-j.val) := by have := j.isLt;omega
  have earlier := M.minimal _ fit ⟨M.route.x,M.route.y,M.route.a,M.route.b,
    M.route.distinct,M.route.first,M.route.last,R.path,fun i=>outside.mp (R.contained i)⟩
  omega

#print axioms chord
#print axioms separated
end Erdos556External.C13SmallCliqueEarGeometry

