module
import all Odd27CycleMixed
import all Even20ShortConnectivity
import all Erdos556External.OddRamp83ExteriorRoutes

namespace Erdos556External.Odd27OrdinaryRaccord
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open EvenDepartureSpan OddRamp83ExteriorRoutes Even47Bicycle
set_option autoImplicit false

def MiddleCloser : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (s : Fin 218),
    Fintype.card V+1=s.val → 109≤s.val →
    (∀ v,Odd27Ramp.minimumDegree 27 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd27LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    14≤p → p≤16 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ a b,P.vertex a≠Q.vertex b) →
      ∀ i j : Fin (p+1),i.val+8 ≤ j.val → j.val ≤ i.val+8 →
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) →
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) → Extends P

def Long : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 218),
    Fintype.card V+1=s.val → 109≤s.val →
    (∀ v,Odd27Ramp.minimumDegree 27 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd27LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),17≤p → p≤52 → Extends P

private def Book (s : Nat) : Prop :=
  let d := Odd27Ramp.minimumDegree 27 s
  let k := Odd27LateRows.links s
  34≤d ∧ s+9≤4*d ∧ 20≤k ∧ 31≤k-1+(4*d-s-3)

private instance (s : Nat) : Decidable (Book s) := by unfold Book;infer_instance

private theorem checked (s : Fin 218) (start : 109≤s.val) : Book s.val := by
  have slices (j : Fin 15) (lower : 6≤j.val) : ∀ off : Fin 16,
      109≤16*j.val+off.val → 16*j.val+off.val≤217 → Book (16*j.val+off.val) := by
    have cases : j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨
        j.val=12 ∨ j.val=13 ∨ j.val=14 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel
  let j : Fin 15 := ⟨s.val/16,by have h:=s.isLt;omega⟩
  let off : Fin 16 := ⟨s.val%16,by omega⟩
  have sum : 16*j.val+off.val=s.val := by dsimp [j,off];omega
  have lower : 6≤j.val := by dsimp [j];omega
  rw [←sum]
  exact slices j lower off (by omega) (by have h:=s.isLt;omega)

theorem ordinary (middle : MiddleCloser) (long : Long) : Odd27CycleMixed.Ordinary := by
  intro V _ G s order start minimum connected p P lo hi
  let d := Odd27Ramp.minimumDegree 27 s.val
  let k := Odd27LateRows.links s.val
  let margin := 4*d-s.val-3
  obtain ⟨stock,raw,width,packing⟩ := checked s start
  change 34≤d at stock
  change s.val+9≤4*d at raw
  change 20≤k at width
  change 31≤k-1+margin at packing
  change (∀ v,d-1≤degree G.Adj v) at minimum
  change (∀ D : Set V,D.ncard<k-1 → (G.induce Dᶜ).Connected) at connected
  by_cases short : p≤13
  · have dense : Fintype.card V+margin≤4*(d-1) := by dsimp [margin];omega
    have room : 6≤margin := by dsimp [margin];omega
    exact Even20ShortConnectivity.extend G minimum (by omega) room dense (by omega)
      connected P lo (by omega)
  by_cases mid : p≤16
  · classical
    by_contra absent
    have payment : p+6≤4*(d-1-(p+2-1)) := by omega
    rcases EvenExteriorBlock.recruit (threshold:=p+2) G minimum (by omega) P payment absent with
      ⟨⟨block⟩⟩|small
    · have space : Enough p 8 (p+2-1) := by
        rw [Enough,ite_eq_left (by decide : 8<14)]
        unfold shortCapacity
        omega
      obtain ⟨i,j,far,near,q,qlong,Q,apart,first,last⟩ :=
        EvenAdaptiveExteriorRoutes.route_from_block G (fun D few=>connected D (by omega))
          P block (by omega) (by omega) (by omega) space
      exact absent (middle G s order start minimum connected (by omega) mid qlong P Q apart i j
        far near first last)
    have card := s.isLt
    rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega
  exact long G s order start minimum connected P (by omega) hi

#print axioms ordinary
end Erdos556External.Odd27OrdinaryRaccord
