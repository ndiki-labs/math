module
public meta import Lean.PrivateName
import all C36CliqueAnchor

namespace Erdos556External.C34SixCenter

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical
set_option autoImplicit false
universe u

macro "c34CenterSplice%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem bridge {V : Type u} (G : SimpleGraph V)
    (P : Path G.Adj 17) (none : ¬Extends P)
    (i j : Fin 17) (ij : i.val < j.val) (near : j.val ≤ i.val+2)
    (x y : V) (newX : ∀ a,P.vertex a≠x) (newY : ∀ a,P.vertex a≠y)
    (enter : G.Adj (P.vertex i) x) (inside : G.Adj x y) (leave : G.Adj y (P.vertex j)) : False := by
  have different : P.vertex i≠P.vertex j := fun equal=>
    (Nat.ne_of_lt ij) (congrArg Fin.val (P.injective equal))
  apply none
  refine (c34CenterSplice%) P i j [P.vertex i,x,y,P.vertex j] ij
    (by change j.val < i.val+3;omega) (by change i.val+3 ≤ j.val+2;omega)
    ?_ rfl rfl rfl ?_
  · exact ⟨by simp [List.nodup_cons,different,newX,newY,fun a=>(newX a).symm,
        fun a=>(newY a).symm,G.ne_of_adj inside],
      .cons enter (.cons inside (.cons leave (.single _)))⟩
  intro v member oldStart oldEnd a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact (oldStart rfl).elim
  · exact newX a
  · exact newY a
  exact (oldEnd rfl).elim

theorem zero_of_nine {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (sixteen : p=16) (none : ¬Extends P)
    (x y : V) (newX : ∀ a,P.vertex a≠x) (newY : ∀ a,P.vertex a≠y)
    (nine : contacts P x=9) (edge : G.Adj x y) :
    contacts P y=0 := by
  classical
  subst p
  let Hit := {i : Fin 17 // G.Adj x (P.vertex i)}
  let bucket (i : Hit) : Fin 9 := ⟨(i.val.val+1)/2,by have h:=i.val.isLt;omega⟩
  have separated (i j : Hit) (step : i.val.val+1=j.val.val) : False :=
    none (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P x newX
      i.val j.val step i.property j.property)
  have inj : Function.Injective bucket := by
    intro i j eq
    have val : (i.val.val+1)/2=(j.val.val+1)/2 := congrArg Fin.val eq
    have cases : i.val.val=j.val.val ∨ i.val.val+1=j.val.val ∨ j.val.val+1=i.val.val := by omega
    rcases cases with equal|next|prior
    · exact Subtype.ext (Fin.ext equal)
    · exact (separated i j next).elim
    exact (separated j i prior).elim
  have count : Fintype.card Hit=Fintype.card (Fin 9) := by
    change Fintype.card Hit=9 at nine
    simpa only [Fintype.card_fin] using nine
  have onto : Function.Surjective bucket :=
    ((Fintype.bijective_iff_injective_and_card bucket).mpr ⟨inj,count⟩).2
  have even (k : Nat) (bound : k≤8) : G.Adj x (P.vertex ⟨2*k,by omega⟩) := by
    induction k with
    | zero =>
        obtain ⟨a,ha⟩ := onto 0
        have value : (a.val.val+1)/2=0 := congrArg Fin.val ha
        have atZero : a.val=(⟨0,by decide⟩ : Fin 17) := Fin.ext (by change a.val.val=0;omega)
        exact atZero ▸ a.property
    | succ k earlier =>
        obtain ⟨a,ha⟩ := onto ⟨k+1,by omega⟩
        have value : (a.val.val+1)/2=k+1 := congrArg Fin.val ha
        have prev : G.Adj x (P.vertex ⟨2*k,by omega⟩) := earlier (by omega)
        have lands : a.val.val=2*(k+1) := by
          by_contra! different
          exact separated ⟨⟨2*k,by omega⟩,prev⟩ a (by change 2*k+1=a.val.val;omega)
        have atEven : a.val=⟨2*(k+1),by omega⟩ := Fin.ext lands
        exact atEven ▸ a.property
  have misses (j : Fin 17) : ¬G.Adj y (P.vertex j) := by
    intro hit
    by_cases start : j.val=0
    · exact bridge G P none j ⟨2,by decide⟩ (by change j.val<2;omega) (by change 2≤j.val+2;omega)
        y x newY newX hit.symm edge.symm (even 1 (by decide))
    let k := (j.val-1)/2
    have bound : k≤8 := by have lim:=j.isLt;dsimp [k];omega
    let i : Fin 17 := ⟨2*k,by omega⟩
    have starts : G.Adj x (P.vertex i) := even k bound
    exact bridge G P none i j (by dsimp [i,k];omega) (by dsimp [i,k];omega)
      x y newX newY starts.symm edge hit
  change Fintype.card {i : Fin 17 // G.Adj y (P.vertex i)}=0
  letI : IsEmpty {i : Fin 17 // G.Adj y (P.vertex i)} := ⟨fun i=>misses i.val i.property⟩
  exact Fintype.card_eq_zero

#print axioms zero_of_nine
end Erdos556External.C34SixCenter
