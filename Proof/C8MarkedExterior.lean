module
import all C8ExteriorCapSeventeen

/-! Christian Hissibini, private. Adding one vertex adjacent to a marked
set preserves C8 avoidance when that set has no six-edge joining path. -/
namespace Erdos556External.C8MarkedExterior
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def adjacency {n : Nat} (G : Graph n) (mark : Fin n → Prop) (a b : Fin (n+1)) : Prop :=
  Fin.lastCases (Fin.lastCases False mark b)
    (fun i=>Fin.lastCases (mark i) (G.Adj i) b) a

def extend {n : Nat} (G : Graph n) (mark : Fin n → Prop) : Graph (n+1) where
  Adj := adjacency G mark
  symmetric := by
    intro a b edge
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [adjacency,Fin.lastCases_last,Fin.lastCases_castSucc] at edge ⊢ <;>
      first | exact edge | exact G.symmetric edge
  loopless := by
    intro a
    induction a using Fin.lastCases
    · simp [adjacency]
    simp [adjacency,G.loopless]

theorem old_adj {n : Nat} (G : Graph n) (mark : Fin n → Prop) (i j : Fin n) :
    (extend G mark).Adj i.castSucc j.castSucc ↔ G.Adj i j := by simp [extend,adjacency]

theorem new_adj {n : Nat} (G : Graph n) (mark : Fin n → Prop) (i : Fin n) :
    (extend G mark).Adj (Fin.last n) i.castSucc ↔ mark i := by simp [extend,adjacency]

theorem volume {n : Nat} (G : Graph n) (mark : Fin n → Prop) :
    (extend G mark).edgeCount =
      G.edgeCount+(List.finRange n).countP (fun i=>by classical exact decide (mark i)) := by
  classical
  let H := extend G mark
  let hosts : List (Fin (n+1)) := (List.finRange n).map Fin.castSucc
  have own : hosts.Nodup := List.Nodup.map (fun a b eq=>Fin.ext (congrArg (fun i : Fin (n+1)=>i.val) eq)) (List.nodup_finRange _)
  have fresh : Fin.last n∉hosts := by
    intro hit
    obtain ⟨u,_,e⟩ := List.mem_map.mp hit
    have eq := congrArg Fin.val e
    change u.val=n at eq
    omega
  have perm : (List.finRange (n+1)).Perm (Fin.last n::hosts) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (List.nodup_cons.mpr ⟨fresh,own⟩)).mpr
    intro a
    refine ⟨fun _=>?_,fun _=>List.mem_finRange _⟩
    induction a using Fin.lastCases
    · simp
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)
  have oldDegree (xs : List (Fin n)) (x : Fin n) :
      H.degreeIn (xs.map Fin.castSucc) x.castSucc=G.degreeIn xs x := by
    unfold Graph.degreeIn
    rw [List.countP_map]
    congr 1
    funext y
    simp only [Function.comp_apply,H,old_adj]
  have oldEdges (xs : List (Fin n)) : H.edgeCountIn (xs.map Fin.castSucc)=G.edgeCountIn xs := by
    induction xs with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons,Graph.edgeCountIn,oldDegree,ih]
  have added : H.degreeIn hosts (Fin.last n)=(List.finRange n).countP (fun i=>decide (mark i)) := by
    unfold Graph.degreeIn
    rw [List.countP_map]
    congr 1
    funext y
    simp only [Function.comp_apply,H,new_adj]
  have all := H.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn] at all
  change H.edgeCount=H.degreeIn hosts (Fin.last n)+H.edgeCountIn ((List.finRange n).map Fin.castSucc) at all
  rw [added,oldEdges,Graph.edgeCountIn_finRange] at all
  exact all.trans (Nat.add_comm _ _)

private def uncast {n : Nat} (i : Fin (n+1)) (notLast : i≠Fin.last n) : Fin n :=
  ⟨i.val,by
    have room := i.isLt
    by_contra there
    apply notLast
    apply Fin.ext
    change i.val=n
    omega⟩

private theorem uncast_eq {n : Nat} (i : Fin (n+1)) (h : i≠Fin.last n) :
    (uncast i h).castSucc=i := Fin.ext rfl

theorem absent {n : Nat} (G : Graph n) (mark : Fin n → Prop) (avoid : ¬ContainsExact G 8)
    (noJoin : ∀ a b,mark a → mark b → ¬Nonempty (G.SimplePath 6 a b)) :
    ¬ContainsExact (extend G mark) 8 := by
  rintro ⟨f,once,edges⟩
  by_cases hasNew : ∃ j,f j=Fin.last n
  · obtain ⟨anchor,hit⟩ := hasNew
    let move (j : Fin 8) := cycleStep anchor j.val
    let rotated := f ∘ move
    have rotInj : Function.Injective rotated := once.comp (cycleRotation_injective anchor)
    have zero : rotated 0=Fin.last n := by
      change f (cycleStep anchor 0)=Fin.last n
      have eq : cycleStep anchor 0=anchor := Fin.ext (by simp [cycleStep,Nat.mod_eq_of_lt anchor.isLt])
      rwa [eq]
    have rim (j : Fin 8) : (extend G mark).Adj (rotated j) (rotated (Erdos556.next j)) := by
      change (extend G mark).Adj (f (move j)) (f (cycleStep anchor ((j.val+1)%8)))
      have step : cycleStep anchor ((j.val+1)%8)=Erdos556.next (move j) := by
        apply Fin.ext
        change (anchor.val+(j.val+1)%8)%8=((anchor.val+j.val)%8+1)%8
        rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
      rw [step]
      exact edges _
    let idx (i : Fin 7) : Fin 8 := ⟨i.val+1,by omega⟩
    have idxInj : Function.Injective idx := by
      intro i j h
      apply Fin.ext
      have v:=congrArg Fin.val h
      change i.val+1=j.val+1 at v
      omega
    have interior (i : Fin 7) : rotated (idx i)≠Fin.last n := by
      intro eq
      have eq' := congrArg Fin.val (rotInj (eq.trans zero.symm))
      change i.val+1=0 at eq'
      omega
    let vertices (i : Fin 7) := uncast (rotated (idx i)) (interior i)
    have cast (i : Fin 7) : (vertices i).castSucc=rotated (idx i) :=
      uncast_eq _ _
    have walk : G.SimplePath 6 (vertices 0) (vertices 6) := by
      refine ⟨vertices,?_,rfl,rfl,?_⟩
      · intro i j h
        exact idxInj (rotInj ((cast i).symm.trans ((congrArg Fin.castSucc h).trans (cast j))))
      intro i
      apply (old_adj G mark _ _).mp
      rw [cast,cast]
      have next : Erdos556.next (idx i.castSucc)=idx i.succ := by
        apply Fin.ext
        change (i.val+1+1)%8=i.val+1+1
        exact Nat.mod_eq_of_lt (by have bound:=i.isLt;omega)
      exact next ▸ rim (idx i.castSucc)
    have first : mark (vertices 0) := by
      apply (new_adj G mark _).mp
      rw [cast,←zero]
      exact rim 0
    have last : mark (vertices 6) := by
      apply (new_adj G mark _).mp
      rw [cast,←zero]
      exact (extend G mark).symmetric (rim 7)
    exact noJoin _ _ first last ⟨walk⟩
  let g (i : Fin 8) := uncast (f i) (fun h=>hasNew ⟨i,h⟩)
  have cast (i : Fin 8) : (g i).castSucc=f i := uncast_eq _ _
  apply avoid
  refine ⟨g,fun i j h=>once ((cast i).symm.trans ((congrArg Fin.castSucc h).trans (cast j))),?_⟩
  intro i
  apply (old_adj G mark _ _).mp
  rw [cast,cast]
  exact edges i

theorem bound {n : Nat} (G : Graph n) (mark : Fin n → Prop) (room : n+1≤17)
    (avoid : ¬ContainsExact G 8)
    (noJoin : ∀ a b,mark a → mark b → ¬Nonempty (G.SimplePath 6 a b)) :
    G.edgeCount+(List.finRange n).countP (fun i=>by classical exact decide (mark i))≤
      C8ExteriorCapSeventeen.cap (n+1) := by
  rw [←volume G mark]
  exact C8ExteriorCapSeventeen.graph (extend G mark) room (absent G mark avoid noJoin)

#print axioms bound
end Erdos556External.C8MarkedExterior
