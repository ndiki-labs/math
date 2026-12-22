module
import all OddSmallWitnessFrame

namespace Erdos556External.OddSmallShortObstruction
open Erdos556 OddWindows LayerRoutes BipartiteLayerTransport
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def point {V : Type} (edge : V → V → Prop) (x : V) : Path edge 1 where
  vertex := fun _ => x
  injective := by intro i j _; exact Fin.ext (by omega)
  step := fun i => Fin.elim0 i

private def trivialRoute {V : Type} (edge : V → V → Prop) (x : V) :
    Route edge [x] 0 x x :=
  ⟨point edge x,rfl,rfl,fun _ => by simp [point]⟩

theorem same {N lower m : Nat} (large : 12≤m) (sides : Bool→List (Fin N))
    (colour : EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y=>colour x y=blue) sides lower (2*m-1))
    (low : lower≤(2*m-4)) (free : ¬MonochromaticCycle (2*m+1) colour)
    (i : Bool) (x y : Fin N) (hx : x∉pool sides) (hy : y∉pool sides) (diff : x≠y)
    (a : Fin N) (ha : a∈sides i) (b : Fin N) (hb : b∈sides i)
    (xa : colour x a=blue) (yb : colour y b=blue) (xy : colour x y=blue) : a=b := by
  by_contra ne
  obtain ⟨route⟩ := paths i i b hb a ha (Ne.symm ne) (2*m-2) (by omega) (by omega) (by simp [parity];omega)
  let short := (trivialRoute (fun u v=>colour u v=blue) y).prepend x (by simpa using diff) xy
  have fresh : ∀ j k,route.path.vertex j≠short.path.vertex k := by
    intro j k eq
    have member := short.inside k
    have which : short.path.vertex k=x ∨ short.path.vertex k=y := by simpa using member
    rcases which with left|right
    · exact hx ((eq.trans left) ▸ route.inside j)
    exact hy ((eq.trans right) ▸ route.inside j)
  have exit : colour (route.path.vertex ⟨(2*m-2),by omega⟩) (short.path.vertex ⟨0,by decide⟩)=blue := by
    rw [short.starts,route.ends]
    exact (sym a x).trans xa
  have enter : colour (short.path.vertex ⟨1,by decide⟩) (route.path.vertex ⟨0,by omega⟩)=blue := by
    rw [short.ends,route.starts]
    exact yb
  have cyc := OddReturn.closePaths colour blue (by omega) (by decide) route.path short.path fresh exit enter
  exact free (by simpa only [show ((2*m-2)+1)+2=2*m+1 by omega] using cyc)

theorem opposite {N lower m : Nat} (large : 12≤m) (sides : Bool→List (Fin N))
    (colour : EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y=>colour x y=blue) sides lower (2*m-1))
    (low : lower≤(2*m-4)) (free : ¬MonochromaticCycle (2*m+1) colour)
    (i : Bool) (x y z : Fin N) (hx : x∉pool sides) (hy : y∉pool sides) (hz : z∉pool sides)
    (dxy : x≠y) (dxz : x≠z) (dyz : y≠z)
    (a : Fin N) (ha : a∈sides i) (b : Fin N) (hb : b∈sides (!i)) (ne : a≠b)
    (xa : colour x a=blue) (zb : colour z b=blue) (xy : colour x y=blue)
    (yz : colour y z=blue) : False := by
  obtain ⟨route⟩ := paths (!i) i b hb a ha (Ne.symm ne) (2*m-3) (by omega) (by omega)
    (by cases i <;> simp [parity] <;> omega)
  let near := (trivialRoute (fun u v=>colour u v=blue) z).prepend y (by simpa using dyz) yz
  let short := near.prepend x (by simp [dxy,dxz]) xy
  have fresh : ∀ j k,route.path.vertex j≠short.path.vertex k := by
    intro j k eq
    have member := short.inside k
    have which : short.path.vertex k=x ∨ short.path.vertex k=y ∨ short.path.vertex k=z := by
      simpa using member
    rcases which with left|mid|right
    · exact hx ((eq.trans left) ▸ route.inside j)
    · exact hy ((eq.trans mid) ▸ route.inside j)
    exact hz ((eq.trans right) ▸ route.inside j)
  have exit : colour (route.path.vertex ⟨(2*m-3),by omega⟩) (short.path.vertex ⟨0,by decide⟩)=blue := by
    rw [short.starts,route.ends]
    exact (sym a x).trans xa
  have enter : colour (short.path.vertex ⟨2,by decide⟩) (route.path.vertex ⟨0,by omega⟩)=blue := by
    rw [short.ends,route.starts]
    exact zb
  have cyc := OddReturn.closePaths colour blue (by omega) (by decide) route.path short.path fresh exit enter
  exact free (by simpa only [show ((2*m-3)+1)+3=2*m+1 by omega] using cyc)

#print axioms same
#print axioms opposite
end Erdos556External.OddSmallShortObstruction
