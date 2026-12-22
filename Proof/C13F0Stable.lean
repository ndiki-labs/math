module
import all C13F0Transport
import all Erdos556External.TwoTerminalRoutes

/-! Christian Hissibini, private. For k=13, a real six-by-seven kernel
with at most three missing cross-edges forces its small side to cover
the graph whenever all cycles have length at most 12. -/
namespace Erdos556External.C13F0Stable

open SimpleGraph
open C13F0Transport (Kernel)
set_option autoImplicit false

private theorem edge_ear {V : Type*} {G : SimpleGraph V} {x y a b : V}
    (P : G.Walk x a) (Q : G.Walk y b) (edge : G.Adj x y)
    (pPath : P.IsPath) (qPath : Q.IsPath)
    (apart : ∀ v,v∈P.support → v∉Q.support) :
    let E := P.reverse.append (Q.cons edge)
    E.IsPath ∧ E.length=P.length+1+Q.length ∧
      ∀ v∈E.support,v∈P.support ∨ v∈Q.support := by
  classical
  let E := P.reverse.append (Q.cons edge)
  have support : E.support=P.support.reverse++Q.support := by
    simp [E,Walk.support_append]
  refine ⟨?_,?_,?_⟩
  · rw [Walk.isPath_def,support,List.nodup_append']
    refine ⟨List.nodup_reverse.mpr pPath.support_nodup,qPath.support_nodup,List.disjoint_left.mpr ?_⟩
    exact fun v mem=>apart v (List.mem_reverse.mp mem)
  · simp [Walk.length_append,Walk.length_cons]
    omega
  · intro v hv
    change v∈E.support at hv
    simpa only [support,List.mem_append,List.mem_reverse] using hv

private theorem start_excluded {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) (path : P.IsPath) (ne : a≠b) :
    a∉P.support.tail := by
  have nz : ¬P.Nil := fun isNil=>ne (path.nil_iff_eq.mp isNil)
  have h := path.support_nodup
  rw [←P.cons_support_tail nz] at h
  rw [←P.support_tail_of_not_nil nz]
  exact (List.nodup_cons.mp h).1

private theorem closed_ear {V : Type*} {G : SimpleGraph V} (K : Kernel G) {a b : V} (ne : a≠b)
    (E : G.Walk a b) (P : G.Walk b a) (ePath : E.IsPath) (pPath : P.IsPath)
    (ear : ∀ v∈E.support,v∈K.vertices → v=a ∨ v=b)
    (body : ∀ v∈P.support,v∈K.vertices) (size : 13≤E.length+P.length) :
    ∃ C : G.Walk a a,C.IsCycle ∧ 13≤C.length := by
  have disjoint : E.support.tail.Disjoint P.support.tail := by
    apply List.disjoint_left.mpr
    intro v vE vP
    have h := ear v (List.mem_of_mem_tail vE) (body v (List.mem_of_mem_tail vP))
    rcases h with rfl|rfl
    · exact start_excluded E ePath ne vE
    exact start_excluded P pPath ne.symm vP
  exact ⟨E.append P,ePath.isCycle_append pPath disjoint (by omega),by
    simpa only [Walk.length_append] using size⟩

theorem independent_outside_small {V : Type*} [Fintype V]
    (G : SimpleGraph V) (K : Kernel G)
    (connected : ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected)
    (ceiling : ∀ {v : V} (P : G.Walk v v),P.IsCycle → P.length<13)
    {x y : V} (hx : x∉Set.range K.A) (hy : y∉Set.range K.A) :
    ¬G.Adj x y := by
  classical
  intro edge
  let U : Finset V := {x,y}
  let D : Finset V := K.vertices.toFinset
  have small : 2≤U.card := by simp [U,edge.ne]
  have large : 2≤D.card := by
    have sub : (Finset.univ.map K.B)⊆D := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      exact Set.mem_toFinset.mpr (Or.inr ⟨i,rfl⟩)
    have bound := Finset.card_le_card sub
    simp at bound
    omega
  obtain ⟨a,b,P,aOnce,bOnce,info,apart⟩ :=
    Erdos556External.TwoTerminalRoutes.recruit G 2 connected U D small large
  have clean (i : Fin 2) (v : V) (mem : v∈(P i).support) (inK : v∈K.vertices) : v=b i :=
    (info i).2.2.2.2 v mem (Set.mem_toFinset.mpr inK)
  have term (i : Fin 2) : b i∈K.vertices := Set.mem_toFinset.mp (info i).2.1
  have outside (i : Fin 2) : a i∉Set.range K.A := by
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
  obtain ⟨ep,len,es⟩ := edge_ear (P 0) (P 1) across (info 0).2.2.1 (info 1).2.2.1
    (apart 0 1 (by decide))
  change E.IsPath at ep
  change E.length=_ at len
  have bound : 1≤E.length := by omega
  have ear (v : V) (mem : v∈E.support) (inK : v∈K.vertices) : v=b 0 ∨ v=b 1 :=
    (es v mem).elim (fun h=>Or.inl (clean 0 v h inK)) (fun h=>Or.inr (clean 1 v h inK))
  have positive (i : Fin 2) (inside : b i∈Set.range K.A) : 0<(P i).length := by
    by_contra! zero
    have ez : (P i).length=0 := by omega
    have isNil := Walk.length_eq_zero_iff.mp ez
    exact outside i (((info i).2.2.1.nil_iff_eq.mp isNil).symm ▸ inside)
  have forbid (W : G.Walk (b 1) (b 0)) (wPath : W.IsPath)
      (wStock : ∀ v∈W.support,v∈K.vertices) (room : 13≤E.length+W.length) : False := by
    obtain ⟨C,cycle,h⟩ := closed_ear K ne E W ep wPath ear wStock room
    exact (Nat.not_lt_of_ge h) (ceiling C cycle)
  rcases term 0 with ⟨i,bi⟩|⟨i,bi⟩ <;> rcases term 1 with ⟨j,bj⟩|⟨j,bj⟩
  · have supply : 3≤E.length := by
      have h := positive 0 ⟨i,bi⟩
      have k := positive 1 ⟨j,bj⟩
      omega
    have sep : j≠i := fun eq=>ne (bi.symm.trans ((congrArg K.A eq).symm.trans bj))
    obtain ⟨W,p,n,stock⟩ := C13F0Transport.on_small K sep
    exact forbid (W.copy bj bi) (by simpa using p) (by simpa using stock) (by
      rw [Walk.length_copy,n];omega)
  · have supply : 2≤E.length := by have h := positive 0 ⟨i,bi⟩; omega
    obtain ⟨W,p,n,stock⟩ := C13F0Transport.across K i j
    exact forbid (W.reverse.copy bj bi) (by simpa using p.reverse) (by simpa using stock) (by
      rw [Walk.length_copy,Walk.length_reverse,n];omega)
  · have supply : 2≤E.length := by have h := positive 1 ⟨j,bj⟩; omega
    obtain ⟨W,p,n,stock⟩ := C13F0Transport.across K j i
    exact forbid (W.copy bj bi) (by simpa using p) (by simpa using stock) (by
      rw [Walk.length_copy,n];omega)
  have sep : j≠i := fun eq=>ne (bi.symm.trans ((congrArg K.B eq).symm.trans bj))
  obtain ⟨W,p,n,stock⟩ := C13F0Transport.on_large K sep
  exact forbid (W.copy bj bi) (by simpa using p) (by simpa using stock) (by
    rw [Walk.length_copy,n];omega)

theorem stable_set {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Kernel G)
    (connected : ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected)
    (ceiling : ∀ {v : V} (P : G.Walk v v),P.IsCycle → P.length<13) :
    ∃ S : Finset V,S.card=Fintype.card V-6 ∧ ∀ x∈S,∀ y∈S,¬G.Adj x y := by
  classical
  let side : Finset V := Finset.univ.map K.A
  let stable : Finset V := Finset.univ \ side
  refine ⟨stable,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ side),Finset.card_univ]
    simp [side]
  intro x hx y hy
  have free {v : V} (mem : v∈stable) : v∉Set.range K.A := by
    rintro ⟨i,rfl⟩
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact independent_outside_small G K connected ceiling (free hx) (free hy)

#check stable_set
#print axioms stable_set
end Erdos556External.C13F0Stable
