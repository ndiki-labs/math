module
public meta import Lean.PrivateName
import all Erdos556External.GraphDeficitCleaning
import all Erdos556External.PanconnectedByDeletion
import all Erdos556External.PrescribedBipartitePaths

/-! Christian Hissibini, private. Keep the original endpoints of both
short links after cleaning the smaller component. A deleted endpoint
is attached by one real edge within that component. -/
namespace Erdos556External.CleanedPrescribedPath

open SimpleGraph Erdos556.OddWindows LayerRoutes
open GraphDeficitCleaning SeparatorGeometry
open scoped Classical
set_option autoImplicit false
universe u

macro "cleanEndFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.PrescribedBipartitePaths name.getId))

theorem prescribed {V : Type u} [Fintype V] (G : SimpleGraph V) {r q : Nat}
    (K : Clean G r) (room : r+5≤Fintype.card V) (degree : ∀ v,r+2≤G.degree v)
    {x y : V} (different : x≠y) (long : 4≤q) (short : q+r<Fintype.card V) :
    Nonempty (ComponentPath G q x y) := by
  classical
  let S := K.removed
  let W := ↥(Sᶜ)
  let H := G.induce Sᶜ
  let pool : List V := (Finset.univ : Finset W).toList.map Subtype.val
  have outsidePool {v : V} (outside : v∉Sᶜ) : v∉pool := by
    intro member
    obtain ⟨u,_,eq⟩ := List.mem_map.mp member
    exact outside (eq ▸ u.property)

  have number : Fintype.card W+S.ncard=Fintype.card V := by
    have count : Nat.card W+S.ncard=Nat.card V := by
      simpa only [←Nat.card_eq_fintype_card] using ActualCoreComponents.complement_order S
    simpa only [Nat.card_eq_fintype_card] using count
  have few : S.ncard≤r := K.few
  have route (a b : W) (distinct : a≠b) (p : Nat) (positive : 2≤p) (bound : p≤q) :
      Nonempty (Route G.Adj pool p a.val b.val) := by
    have size : 5≤Fintype.card W := by omega
    obtain ⟨P⟩ := PanconnectedByDeletion.prescribed_path H size K.minimum distinct positive
      (by omega : p<Fintype.card W)
    let P' : Path G.Adj (p+1) :=
      ⟨fun i=>(P.path.vertex i).val,fun _ _ same=>P.path.injective (Subtype.ext same),P.path.step⟩
    exact ⟨⟨P',congrArg Subtype.val P.starts,congrArg Subtype.val P.ends,
      fun i=>List.mem_map.mpr ⟨P.path.vertex i,by simp,rfl⟩⟩⟩
  have nextTo (v avoid : V) : ∃ u : W,G.Adj v u.val ∧ u.val≠avoid := by
    let stock := {u : W // G.Adj v u.val}
    have degreeV := degree v
    have old := PrescribedBipartitePaths.neighbours_after_deletion G S v
    have enough : 2≤Fintype.card stock := by
      change TwoPathExtension.degree G.Adj v≤Fintype.card stock+S.ncard at old
      have same : TwoPathExtension.degree G.Adj v=G.degree v := by
        rw [←G.card_neighborSet_eq_degree]
        exact Fintype.card_congr (Equiv.refl _)
      rw [same] at old
      omega
    obtain ⟨u,separate⟩ := (cleanEndFact% Erdos556External.PrescribedBipartitePaths.exists_value_ne)
      (fun u : stock=>u.val.val) (by intro a b same;exact Subtype.ext (Subtype.ext same))
      enough avoid
    exact ⟨u.val,u.property,separate⟩
  by_cases hx : x∈Sᶜ
  · let a : W := ⟨x,hx⟩
    by_cases hy : y∈Sᶜ
    · let b : W := ⟨y,hy⟩
      obtain ⟨P⟩ := route a b (fun same=>different (congrArg Subtype.val same)) q (by omega) (by omega)
      exact ⟨⟨P.path,P.starts,P.ends⟩⟩
    obtain ⟨b,edge,separate⟩ := nextTo y x
    obtain ⟨P⟩ := route a b (fun same=>separate (congrArg Subtype.val same.symm))
      (q-1) (by omega) (by omega)
    let Q := P.append y (outsidePool hy) edge.symm
    have len : q-1+1=q := by omega
    exact len ▸ ⟨⟨Q.path,Q.starts,Q.ends⟩⟩
  by_cases hy : y∈Sᶜ
  · let b : W := ⟨y,hy⟩
    obtain ⟨a,edge,separate⟩ := nextTo x y
    obtain ⟨P⟩ := route a b (fun same=>separate (congrArg Subtype.val same))
      (q-1) (by omega) (by omega)
    let Q := P.prepend x (outsidePool hx) edge
    have len : q-1+1=q := by omega
    exact len ▸ ⟨⟨Q.path,Q.starts,Q.ends⟩⟩
  obtain ⟨a,first,_⟩ := nextTo x y
  obtain ⟨b,last,separate⟩ := nextTo y a.val
  obtain ⟨P⟩ := route a b (fun same=>separate (congrArg Subtype.val same.symm))
    (q-2) (by omega) (by omega)
  have freshY : y∉x::pool := by
    intro inside
    rcases List.mem_cons.mp inside with same | rest
    · exact different same.symm
    exact outsidePool hy rest
  let Q := (P.prepend x (outsidePool hx) first).append y freshY last.symm
  have len : q-2+1+1=q := by omega
  exact len ▸ ⟨⟨Q.path,Q.starts,Q.ends⟩⟩

#print axioms prescribed

end Erdos556External.CleanedPrescribedPath
