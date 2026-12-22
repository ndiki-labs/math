module
public meta import Lean.PrivateName
import all C12ExteriorFromConnectivity
import all C12ExteriorEar
import all C13StabilityOnColourBlocks
import all C13BipartiteBlock
import all C12ShortCircumference

/-! Christian Hissibini, private. A nontrivial component outside a clique
has a shortest connection between distinct anchors of the actual clique. -/
namespace Erdos556External.C13CliqueAnchoredConnection

open RamseyC12 C12ExteriorGeodesic SimpleGraph
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "colourDeletion%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityOnColourBlocks name.getId))

abbrev Exterior {n r : Nat} (f : Fin r ↪ Fin n) : Set (Fin n) :=
  ((∅ : Set (Fin n))∪Set.range f)ᶜ

abbrev Connection {n r : Nat} (G : Graph n) (f : Fin r ↪ Fin n) :=
  MinimumConnection ((physicalGraph G).induce (Exterior f))
    (fun u j=>G.adj u.val (f j)=true) (fun j=>j∉(∅ : Set (Fin r)))

theorem recruit {n r : Nat} (G : Graph n) (f : Fin r ↪ Fin n) (cliqueSize : 2≤r)
    (large : r+20<n) (two : (relation G).IsTwoConnected)
    (stable : StableCap (relation G) 20) : Nonempty (Connection G f) := by
  classical
  let H := physicalGraph G
  let Q := Set.range f
  let K := Finset.univ.map f
  have Ksize : K.card=r := by simp [K]
  have Kmem (z : Fin n) : z∈K ↔ z∈Q := by simp [K,Q,Set.mem_range]
  have outside : Kᶜ.card=n-r := by rw [Finset.card_compl,Fintype.card_fin,Ksize]
  let F := H.induce Qᶜ
  have edge : ∃ x y : ↥Qᶜ,F.Adj x y := by
    by_contra! no
    have h := stable Kᶜ (by
      intro x hx y hy adj
      have xout : x∈Qᶜ := fun hit=>Finset.mem_compl.mp hx ((Kmem x).mpr hit)
      have yout : y∈Qᶜ := fun hit=>Finset.mem_compl.mp hy ((Kmem y).mpr hit)
      exact no ⟨x,xout⟩ ⟨y,yout⟩ adj)
    omega
  have eqGraph : H=C13StabilityOnColourBlocks.actual (relation G) := rfl
  have removed (v : Fin n) : (H.induce ({v}ᶜ : Set (Fin n))).Connected := by
    rw [eqGraph]
    exact (colourDeletion% Erdos556External.C13StabilityOnColourBlocks.deletionConnected) (relation G) two v
  have base : (H.induce ((∅ : Set (Fin n))ᶜ)).Connected := by
    rw [eqGraph]
    exact (colourDeletion% Erdos556External.C13StabilityOnColourBlocks.all_small) _ (by omega)
      (fun v=>eqGraph ▸ removed v) ∅ (by simp)
  exact C12ExteriorFromConnectivity.minimum_connection_from_edge G
    cliqueSize f f.injective ∅ ∅ (by simp) ⟨⟨0,by omega⟩,by simp⟩
    (by rw [Set.image_empty,Set.empty_union];exact base)
    (fun v=>by rw [Set.empty_union];exact removed v)
    (by rw [Set.empty_union];exact edge)

theorem no_chord {n r : Nat} {G : Graph n} {f : Fin r ↪ Fin n} (C : Connection G f)
    (i j : Nat) (fits : j≤C.walk.length) (gap : i+2≤j) :
    ¬ G.adj (C.walk.getVert i).val (C.walk.getVert j).val=true := by
  intro chord
  have adjacent : ((physicalGraph G).induce (Exterior f)).Adj
      (C.walk.getVert i) (C.walk.getVert j) := chord
  let p := (C.walk.take i).append (Walk.cons adjacent (C.walk.drop j))
  have pressure := C.minimal C.x C.y C.pair p
  have length : (Walk.cons adjacent (C.walk.drop j)).length=C.walk.length-j+1 := by
    rw [Walk.length_cons,Walk.drop_length]
  simp only [p,Walk.length_append,Walk.take_length,length,
    min_eq_left (show i≤C.walk.length by omega)] at pressure
  omega

#print axioms recruit
#print axioms no_chord
end Erdos556External.C13CliqueAnchoredConnection
