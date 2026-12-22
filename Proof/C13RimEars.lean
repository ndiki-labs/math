module
public meta import Lean.PrivateName
import all C13RimGeometry
import all Erdos556External.TwoTerminalRoutes

/-! Christian Hissibini, private. An actual exterior edge yields a clean
ear of at least three edges. A single attachment can be connected to
a different rim vertex through the same exterior component. -/
namespace Erdos556External.C13RimEars

open SimpleGraph C13StabilityRecruitment C13RimGeometry
set_option autoImplicit false

def Clean {V : Type} {G : SimpleGraph V} (C : Rim G) {x y : V} (P : G.Walk x y) : Prop :=
  ∀ v∈P.support,v∈Set.range C.vertex → v=x ∨ v=y

macro "rimEarFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13F0Stable name.getId))

theorem forbidden {V : Type} {G : SimpleGraph V} (C : Rim G) (ceiling : CycleCeiling G)
    {x y : V} (ne : x≠y) (E : G.Walk x y) (P : G.Walk y x)
    (ear : E.IsPath) (clean : Clean C E) (body : P.IsPath)
    (within : ∀ v∈P.support,v∈Set.range C.vertex) (size : 13≤E.length+P.length) : False := by
  have apart : E.support.tail.Disjoint P.support.tail := by
    apply List.disjoint_left.mpr
    intro v inE inP
    rcases clean v (List.mem_of_mem_tail inE) (within v (List.mem_of_mem_tail inP)) with rfl|rfl
    · exact (rimEarFact% Erdos556External.C13F0Stable.start_excluded) E ear ne inE
    exact (rimEarFact% Erdos556External.C13F0Stable.start_excluded) P body ne.symm inP
  have made := ear.isCycle_append body apart (by omega)
  have large := ceiling (E.append P) made
  rw [Walk.length_append] at large
  omega

theorem from_edge {V : Type} [Fintype V] {G : SimpleGraph V} (C : Rim G)
    (connected : ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected)
    {x y : V} (edge : G.Adj x y) (hx : x∉Set.range C.vertex) (hy : y∉Set.range C.vertex) :
    ∃ i j : Fin 12,i≠j ∧ ∃ E : G.Walk (C.vertex i) (C.vertex j),
      E.IsPath ∧ 3≤E.length ∧ Clean C E := by
  classical
  let U : Finset V := {x,y}
  let D : Finset V := Finset.univ.map C.vertex
  have small : 2≤U.card := by simp [U,edge.ne]
  have large : 2≤D.card := by simp [D]
  have physical (v : V) : v∈D ↔ v∈Set.range C.vertex := by simp [D]
  obtain ⟨a,b,P,aOnce,bOnce,info,apart⟩ :=
    Erdos556External.TwoTerminalRoutes.recruit G 2 connected U D small large
  have clean (i : Fin 2) (v : V) (mem : v∈(P i).support) (rim : v∈Set.range C.vertex) : v=b i :=
    (info i).2.2.2.2 v mem ((physical v).mpr rim)
  have term (i : Fin 2) : b i∈Set.range C.vertex := (physical _).mp (info i).2.1
  have outside (i : Fin 2) : a i∉Set.range C.vertex := by
    have emp : a i∈({x,y} : Finset V) := (info i).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at emp
    rcases emp with h|h
    · rwa [h]
    rwa [h]
  have ne : b 0≠b 1 := fun eq=>by have h := bOnce eq; omega
  have aDiff : a 0≠a 1 := fun eq=>by have h := aOnce eq; omega
  have across : G.Adj (a 0) (a 1) := by
    have a0 : a 0∈({x,y} : Finset V) := (info 0).1
    have a1 : a 1∈({x,y} : Finset V) := (info 1).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at a0 a1
    rcases a0 with l|l <;> rcases a1 with r|r
    · exact (aDiff (l.trans r.symm)).elim
    · simpa only [l,r] using edge
    · simpa only [l,r] using edge.symm
    exact (aDiff (l.trans r.symm)).elim
  let E : G.Walk (b 0) (b 1) := (P 0).reverse.append ((P 1).cons across)
  obtain ⟨ep,len,es⟩ := (rimEarFact% Erdos556External.C13F0Stable.edge_ear)
    (P 0) (P 1) across (info 0).2.2.1 (info 1).2.2.1 (apart 0 1 (by decide))
  change E.IsPath at ep
  change E.length=_ at len
  have positive (i : Fin 2) : 0<(P i).length := by
    by_contra! zero
    have isNil := Walk.length_eq_zero_iff.mp (show (P i).length=0 by omega)
    exact outside i (((info i).2.2.1.nil_iff_eq.mp isNil).symm ▸ term i)
  have ear (v : V) (mem : v∈E.support) (inRim : v∈Set.range C.vertex) : v=b 0 ∨ v=b 1 :=
    (es v mem).elim (fun h=>Or.inl (clean 0 v h inRim)) (fun h=>Or.inr (clean 1 v h inRim))
  obtain ⟨i,atI⟩ := term 0
  obtain ⟨j,atJ⟩ := term 1
  have distinct : i≠j := fun eq=>ne (atI.symm.trans ((congrArg C.vertex eq).trans atJ))
  refine ⟨i,j,distinct,E.copy atI.symm atJ.symm,by simpa using ep,?_,?_⟩
  · rw [Walk.length_copy,len]
    have h := positive 0
    have k := positive 1
    omega
  intro v mem onRim
  rw [Walk.support_copy] at mem
  simpa only [←atI,←atJ] using ear v mem onRim

private theorem prefix_to_set {W : Type} {G : SimpleGraph W} (S : Set W)
    {u v : W} (P : G.Walk u v) (simple : P.IsPath) (outside : u∉S) (ends : v∈S) :
    ∃ z : W,z∈S ∧ ∃ Q : G.Walk u z,Q.IsPath ∧ 0<Q.length ∧
      Q.support⊆P.support ∧ ∀ t∈Q.support,t∈S → t=z := by
  classical
  induction P with
  | nil => exact (outside ends).elim
  | @cons a b c edge tail ih =>
    by_cases seen : b∈S
    · let Q : G.Walk a b := .cons edge .nil
      refine ⟨b,seen,Q,?_,by simp [Q,Walk.length_cons],?_,?_⟩
      · simp [Q,Walk.isPath_def,edge.ne]
      · intro t ht
        change t∈[a,b] at ht
        rcases List.mem_cons.mp ht with rfl|endEdge
        · exact List.mem_cons_self
        have eq : t=b := List.mem_singleton.mp endEdge
        exact eq.symm ▸ List.mem_cons_of_mem _ tail.start_mem_support
      · intro t ht inside
        change t∈[a,b] at ht
        rcases List.mem_cons.mp ht with rfl|endEdge
        · exact (outside inside).elim
        exact List.mem_singleton.mp endEdge
    obtain ⟨z,located,Q,qPath,length,subset,only⟩ := ih simple.of_cons seen ends
    let R : G.Walk a z := .cons edge Q
    refine ⟨z,located,R,?_,?_,?_,?_⟩
    · have noA : a∉tail.support := (List.nodup_cons.mp simple.support_nodup).1
      rw [Walk.isPath_def]
      change (a::Q.support).Nodup
      exact List.nodup_cons.mpr ⟨fun h=>noA (subset h),qPath.support_nodup⟩
    · change 0<Q.length+1
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|later
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (subset later)
    · intro t ht locatedThere
      rcases List.mem_cons.mp ht with rfl|later
      · exact (outside locatedThere).elim
      exact only t later locatedThere

theorem from_attachment {V : Type} {G : SimpleGraph V} (C : Rim G) (deletion : DeletionConnected G)
    (i : Fin 12) {w : V} (outside : w∉Set.range C.vertex) (touch : G.Adj (C.vertex i) w) :
    ∃ j : Fin 12,i≠j ∧ ∃ E : G.Walk (C.vertex i) (C.vertex j),
      E.IsPath ∧ 2≤E.length ∧ Clean C E := by
  classical
  let x := C.vertex i
  let H := G.induce ({x}ᶜ : Set V)
  let U : ↥({x}ᶜ : Set V) := ⟨w,touch.ne.symm⟩
  let Y : ↥({x}ᶜ : Set V) := ⟨C.vertex (i+1),(C.step i).ne.symm⟩
  let S := {v : ↥({x}ᶜ : Set V) | v.val∈Set.range C.vertex}
  obtain ⟨walk⟩ := deletion x U Y
  obtain ⟨v,visited,P,path,len,_,meet⟩ :=
    prefix_to_set S walk.bypass walk.bypass_isPath outside (show Y∈S from ⟨i+1,rfl⟩)
  obtain ⟨j,same⟩ := visited
  have distinct : i≠j := fun eq=>v.property (same.symm.trans (congrArg C.vertex eq.symm))
  let map : H →g G := ⟨Subtype.val,fun edge=>edge⟩
  let Q := P.map map
  have qPath : Q.IsPath := (Walk.isPath_map_iff_of_injective (f:=map) Subtype.val_injective).2 path
  have free : x∉Q.support := by
    intro hx
    rw [Walk.support_map,List.mem_map] at hx
    obtain ⟨z,_,eq⟩ := hx
    exact z.property eq
  let E : G.Walk x v.val := .cons touch Q
  have ePath : E.IsPath := by
    rw [Walk.isPath_def]
    change (x::Q.support).Nodup
    exact List.nodup_cons.mpr ⟨free,qPath.support_nodup⟩
  refine ⟨j,distinct,E.copy rfl same.symm,by simpa using ePath,?_,?_⟩
  · rw [Walk.length_copy]
    change 2≤Q.length+1
    simp only [Q,Walk.length_map]
    omega
  intro t mem loc
  rw [Walk.support_copy] at mem
  rcases List.mem_cons.mp mem with fst|later
  · exact Or.inl fst
  rw [Walk.support_map,List.mem_map] at later
  obtain ⟨z,inP,rfl⟩ := later
  exact Or.inr ((congrArg Subtype.val (meet z inP loc)).trans same.symm)

#print axioms from_attachment
#print axioms forbidden
#print axioms from_edge
end Erdos556External.C13RimEars
