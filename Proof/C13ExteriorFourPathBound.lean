module
public meta import Lean.PrivateName
import all C13Order43ExteriorLedger

/-! Christian Hissibini, private. If an exterior path of length four
cannot have two high endpoints, their induced and cross counts are small. -/
namespace Erdos556External.C13ExteriorFourPathBound

open RamseyC12 C13PathsOnDisjointSets
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

macro "pathLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43ExteriorLedger name.getId))

theorem cuts {n : Nat} (G : Graph n) (H L : Finset (Fin n)) (apart : Disjoint H L)
    (avoid : ∀ x∈H,∀ y∈H,
      ¬Nonempty (On (relation G) 4 x y (↑(H∪L) : Set (Fin n)))) :
    G.edgeCountIn H.toList≤3*H.card ∧ directed G H L≤H.card+2*L.card := by
  classical
  constructor
  · by_contra! many
    obtain ⟨x,y,⟨P⟩⟩ := (pathLedger% Erdos556External.C13Order43ExteriorLedger.path_four) G H many
    exact avoid x (head_mem P) y (tail_mem P)
      ⟨⟨P.path,fun i=>Finset.mem_union_left _ (P.contained i)⟩⟩
  let large := L.filter (fun z=>3≤(row G H z).card)
  let small := L\large
  have sub : large⊆L := Finset.filter_subset _ _
  have all : large∪small=L := Finset.union_sdiff_of_subset sub
  have disjoint : Disjoint large small :=
    Finset.disjoint_left.mpr (fun _ h hS=>(Finset.mem_sdiff.mp hS).2 h)
  have distinctRows (u : Fin n) (hu : u∈large) (v : Fin n) (hv : v∈large) (uv : u≠v) :
      Disjoint (row G H u) (row G H v) := by
    apply Finset.disjoint_left.mpr
    intro y yu yv
    have uCard : 3≤(row G H u).card := (Finset.mem_filter.mp hu).2
    have vCard : 3≤(row G H v).card := (Finset.mem_filter.mp hv).2
    have uBig : 0<((row G H u).erase y).card := by rw [Finset.card_erase_of_mem yu];omega
    obtain ⟨x,xHere⟩ := Finset.card_pos.mp uBig
    obtain ⟨xy,xu⟩ := Finset.mem_erase.mp xHere
    have vBig : 0<(((row G H v).erase y).erase x).card := by
      by_cases hx : x∈(row G H v).erase y
      · rw [Finset.card_erase_of_mem hx,Finset.card_erase_of_mem yv];omega
      rw [Finset.erase_eq_of_notMem hx,Finset.card_erase_of_mem yv]
      omega
    obtain ⟨z,zHere⟩ := Finset.card_pos.mp vBig
    obtain ⟨zx,zy,zv⟩ := (Finset.mem_erase.mp zHere).imp_right Finset.mem_erase.mp
    obtain ⟨xH,ux⟩ := Finset.mem_filter.mp xu
    obtain ⟨yH,uy⟩ := Finset.mem_filter.mp yu
    obtain ⟨_,vy⟩ := Finset.mem_filter.mp yv
    obtain ⟨zH,vz⟩ := Finset.mem_filter.mp zv
    have different {a b : Fin n} (ha : a∈H) (hb : b∈L) : a≠b :=
      fun eq=>Finset.disjoint_left.mp apart ha (eq ▸ hb)
    have xuNe := different xH (sub hu)
    have xvNe := different xH (sub hv)
    have yuNe := different yH (sub hu)
    have yvNe := different yH (sub hv)
    have zuNe := different zH (sub hu)
    have zvNe := different zH (sub hv)
    let f : Fin 5→Fin n := ![x,u,y,v,z]
    have once : Function.Injective f := by
      intro i j eq
      fin_cases i <;> fin_cases j <;>
        simp_all [f,Ne.symm xy,Ne.symm zx,Ne.symm zy,Ne.symm uv,Ne.symm xuNe,
          Ne.symm xvNe,Ne.symm yuNe,Ne.symm yvNe,Ne.symm zuNe,Ne.symm zvNe]
    have steps (i : Fin 4) : (relation G).Adj (f i.castSucc) (f i.succ) := by
      have xu' : (relation G).Adj x u := (relation G).symmetric ux
      have yv' : (relation G).Adj y v := (relation G).symmetric vy
      fin_cases i
      · exact xu'
      · exact uy
      · exact yv'
      exact vz
    have inAll (i : Fin 5) : f i∈H∪L := by
      fin_cases i
      · exact Finset.mem_union_left _ xH
      · exact Finset.mem_union_right _ (sub hu)
      · exact Finset.mem_union_left _ yH
      · exact Finset.mem_union_right _ (sub hv)
      exact Finset.mem_union_left _ zH
    exact avoid x xH z zH ⟨⟨⟨f,once,rfl,rfl,steps⟩,inAll⟩⟩
  have contained : large.biUnion (row G H)⊆H := by
    intro y hy
    obtain ⟨z,_,spot⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp spot).1
  have largeFee := Finset.card_le_card contained
  rw [Finset.card_biUnion distinctRows] at largeFee
  have smallRow (z : Fin n) (hz : z∈small) : (row G H z).card≤2 := by
    obtain ⟨inL,notLarge⟩ := Finset.mem_sdiff.mp hz
    by_contra! sized
    exact notLarge (Finset.mem_filter.mpr ⟨inL,sized⟩)
  have smallFee := Finset.sum_le_sum smallRow
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at smallFee
  have smallCap := Finset.card_le_card (Finset.sdiff_subset : small⊆L)
  change small.card≤L.card at smallCap
  calc
    directed G H L = (∑ z∈large,(row G H z).card)+(∑ z∈small,(row G H z).card) := by
      rw [symmetric G H L,directed_rows,←all,Finset.sum_union disjoint]
    _ ≤ H.card+2*L.card := by omega

#print axioms cuts
end Erdos556External.C13ExteriorFourPathBound
