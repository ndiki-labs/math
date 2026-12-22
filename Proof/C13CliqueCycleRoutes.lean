module
public meta import Lean.PrivateName
import all C13CliqueAnchoredConnection
import all C13CliqueRestrictedEar
import all Erdos556External.TwoTerminalRoutes

/-! Christian Hissibini, private. A cycle off the clique recruits
two disjoint terminal-clean routes to the clique. Its longer arc then
supplies an exterior return above the required length. -/
namespace Erdos556External.C13CliqueCycleRoutes

open RamseyC12 C12RostaFrame C12ExteriorGeodesic C13CliqueRestrictedEar C13PathsOnDisjointSets SimpleGraph
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "cliqueDeletion%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityOnColourBlocks name.getId))

private def joinAt {n p q : Nat} {H : RamseyC9.Graph n} {x y z : Fin n} {A B : Set (Fin n)}
    (P : On H p x y A) (Q : On H q y z B)
    (only : ∀ v∈A, v∈B→v=y) : On H (p+q) x z (A∪B) := by
  let meet (i : Fin (p+1)) (j : Fin (q+1)) (eq : P.path.vertex i=Q.path.vertex j) :=
    only (P.path.vertex i) (P.contained i) (eq.symm ▸ Q.contained j)
  refine ⟨P.path.join Q.path meet,?_⟩
  intro i
  by_cases early : i.val<p
  · rw [P.path.join_vertex_left Q.path meet i early]
    exact Or.inl (P.contained _)
  rw [P.path.join_vertex_right Q.path meet i (by omega)]
  exact Or.inr (Q.contained _)

private theorem longer_arc {k minimum : Nat} (big : 3≤k) (twice : 2*minimum≤k+1)
    (i j : Fin k) (ne : i≠j) :
    ∃ l,minimum≤l ∧ l<k ∧ (cycleStep i l=j ∨ cycleStep j l=i) := by
  have forward (a b : Fin k) (order : a.val < b.val) :
      ∃ l,minimum≤l ∧ l<k ∧ (cycleStep a l=b ∨ cycleStep b l=a) := by
    have ar := a.isLt
    have br := b.isLt
    by_cases distant : minimum≤b.val-a.val
    · refine ⟨b.val-a.val,distant,by omega,Or.inl (Fin.ext ?_)⟩
      change (a.val+(b.val-a.val))%k=b.val
      rw [show a.val+(b.val-a.val)=b.val by omega,Nat.mod_eq_of_lt br]
    refine ⟨k-(b.val-a.val),by omega,by omega,Or.inr (Fin.ext ?_)⟩
    change (b.val+(k-(b.val-a.val)))%k=a.val
    rw [show b.val+(k-(b.val-a.val))=a.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ar]
  by_cases order : i.val < j.val
  · exact forward i j order
  have flipped : j.val < i.val := by
    by_contra! other
    exact ne (Fin.ext (by omega))
  obtain ⟨l,lo,hi,pos⟩ := forward j i flipped
  exact ⟨l,lo,hi,pos.symm⟩

theorem route {n k size minimum : Nat} (G : Graph n) (f : Fin size ↪ Fin n) (stock : 2≤size)
    (two : (relation G).IsTwoConnected) (r : Rim G k) (large : 3≤k)
    (twice : 2*minimum≤k+1) (outside : Disjoint (Set.range r.vertices) (Set.range f)) :
    ∃ l,minimum≤l ∧ Nonempty (Route G f l) := by
  classical
  let H := physicalGraph G
  let A := Finset.univ.map r.vertices
  let B := Finset.univ.map f
  have twoA : 2≤A.card := by simp [A];omega
  have twoB : 2≤B.card := by simp [B];exact stock
  have inA (x : Fin n) : x∈A ↔ x∈Set.range r.vertices := by simp [A,Set.mem_range]
  have inB (x : Fin n) : x∈B ↔ x∈Set.range f := by simp [B,Set.mem_range]
  have connected (S : Set (Fin n)) (small : S.ncard<2) : (H.induce Sᶜ).Connected := by
    change ((C13StabilityOnColourBlocks.actual (relation G)).induce Sᶜ).Connected
    exact (cliqueDeletion% Erdos556External.C13StabilityOnColourBlocks.all_small) _ two.1
      ((cliqueDeletion% Erdos556External.C13StabilityOnColourBlocks.deletionConnected) _ two) S small
  obtain ⟨a,b,P,onceA,onceB,info,disj⟩ :=
    Erdos556External.TwoTerminalRoutes.recruit H 2 connected A B twoA twoB
  have endsDistinct (i : Fin 2) : a i≠b i := fun eq=>
    Set.disjoint_left.mp outside ((inA _).mp (info i).1) ((inB _).mp (eq.symm ▸ (info i).2.1))
  have positive (i : Fin 2) : 0<(P i).length := by
    by_contra! no
    exact endsDistinct i ((info i).2.2.1.nil_iff_eq.mp (Walk.length_eq_zero_iff.mp (by omega : (P i).length=0)))
  let d (i : Fin 2) := (P i).length-1
  let z (i : Fin 2) := (P i).getVert (d i)
  let support (i : Fin 2) : Set (Fin n) := {w | w∈(P i).support ∧ w∉B}
  have trunc (i : Fin 2) : On (relation G) (d i) (a i) (z i) (support i) := by
    let path := P i
    have room : d i+1=path.length := by have := positive i;dsimp [d,path];omega
    let vertex (j : Fin (d i+1)) := path.getVert j.val
    have fits (j : Fin (d i+1)) : j.val≤path.length := by have := j.isLt;omega
    refine ⟨⟨vertex,?_,path.getVert_zero,rfl,?_⟩,?_⟩
    · intro t u eq
      change path.getVert t.val=path.getVert u.val at eq
      exact Fin.ext ((info i).2.2.1.getVert_injOn (fits t) (fits u) eq)
    · intro j
      exact path.adj_getVert_succ (by have := j.isLt;omega)
    intro j
    have lives : vertex j∈path.support := path.getVert_mem_support j.val
    refine ⟨lives,?_⟩
    intro touched
    have atEnd := (info i).2.2.2.2 _ lives touched
    have eq : path.getVert j.val=path.getVert path.length := by rwa [path.getVert_length]
    have ended := (info i).2.2.1.getVert_injOn (fits j) (Nat.le_refl _) eq
    change j.val=path.length at ended
    have bound := j.isLt
    omega
  have attached (i : Fin 2) : H.Adj (z i) (b i) := by
    have h : d i+1=(P i).length := by have := positive i;dsimp [d];omega
    have e := (P i).adj_getVert_succ (show d i<(P i).length by omega)
    rw [h,(P i).getVert_length] at e
    exact e
  obtain ⟨u,eu⟩ := (inA _).mp (info 0).1
  obtain ⟨v,ev⟩ := (inA _).mp (info 1).1
  have diff : u≠v := fun eq=>(by decide : (0:Fin 2)≠1)
    (onceA (eu.symm.trans ((congrArg r.vertices eq).trans ev)))
  obtain ⟨l,lMin,lMax,orient⟩ := longer_arc large twice u v diff
  obtain ⟨arc⟩ := C13PathsOnDisjointSets.rim G r lMax orient
  let middle : On (relation G) l (a 0) (a 1) (Set.range r.vertices) :=
    ⟨arc.path.reframe eu ev,arc.contained⟩
  let first : On (relation G) (d 0) (z 0) (a 0) (support 0) :=
    ⟨(trunc 0).path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using (trunc 0).contained i.rev⟩
  have meets0 (w : Fin n) (h : w∈support 0) (inRim : w∈Set.range r.vertices) : w=a 0 :=
    (info 0).2.2.2.1 w h.1 ((inA w).mpr inRim)
  have meets1 (w : Fin n) (h : w∈support 0∪Set.range r.vertices) (k : w∈support 1) : w=a 1 := by
    rcases h with h|h
    · exact (disj 0 1 (by decide) w h.1 k.1).elim
    exact (info 1).2.2.2.1 w k.1 ((inA w).mpr h)
  let whole := joinAt (joinAt first middle meets0) (trunc 1) meets1
  obtain ⟨u0,eq0⟩ := (inB _).mp (info 0).2.1
  obtain ⟨u1,eq1⟩ := (inB _).mp (info 1).2.1
  have distinct : u0≠u1 := fun eq=>(by decide : (0:Fin 2)≠1)
    (onceB (eq0.symm.trans ((congrArg f eq).trans eq1)))
  refine ⟨d 0+l+d 1,by omega,⟨⟨z 0,z 1,u0,u1,distinct,?_,?_,whole.path,?_⟩⟩⟩
  · rw [eq0];exact attached 0
  · rw [eq1];exact attached 1
  intro i bad
  rcases whole.contained i with (mem|rim)|mem
  · exact mem.2 ((inB _).mpr bad)
  · exact Set.disjoint_left.mp outside rim bad
  exact mem.2 ((inB _).mpr bad)

#print axioms route
end Erdos556External.C13CliqueCycleRoutes
