module
public meta import Lean.PrivateName
import all C13Order47LongContactPaths

/-! Christian Hissibini, private. The order-48 and order-49 witnesses use five contacts on
one prescribed return. Paths outside the return are supplied by the real
exterior, and the witness reconnects them using the two fixed clique anchors. -/
namespace Erdos556External.C13Order48To49LongContactPaths

open RamseyC12 C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def len (mode : Fin 4) : Nat := (#[17,18,19,20] : Array Nat)[mode.val]?.getD 17
def crown (mode : Fin 4) : Fin 3 := (#[0,1,2,2] : Array (Fin 3))[mode.val]?.getD 0
def ret (mode : Fin 4) : Nat := (#[4,3,2,2] : Array Nat)[mode.val]?.getD 2

private def compatible (mode : Fin 4) (i j : Nat) : Prop :=
  i<j → j-i≠11 ∧ ¬(i+3≤j ∧ j-i≤len mode+2-threshold (crown mode))

private instance (mode : Fin 4) (i j : Nat) : Decidable (compatible mode i j) := by
  unfold compatible
  infer_instance

private def positions (mode : Fin 4) : Finset Nat :=
  Finset.range 6 ∪ Finset.Icc (len mode-5) (len mode)

private def rows (mode : Fin 4) : Finset (Finset Nat) :=
  ((positions mode).powersetCard 5).filter
    (fun A=>∀ i∈A,∀ j∈A,compatible mode i j)

private def witnesses (mode : Fin 4) (i j : Nat) (r : Fin 5) : Prop :=
  i≠j ∧ 0<r.val ∧ r.val<clique (crown mode) ∧
    (len mode-C13Order45ChordRoutes.distance i j)+2+r.val+ret mode+2=13

private instance (mode : Fin 4) (i j : Nat) (r : Fin 5) : Decidable (witnesses mode i j r) := by
  unfold witnesses
  infer_instance

private def catalogue : Fin 4 → Finset (Finset Nat)
  | 0 => {{0,1,2,14,15},{0,1,2,14,16},{0,1,2,15,16},{0,1,2,15,17},{0,1,2,16,17},{0,1,13,14,15},{0,1,14,15,16},{0,1,15,16,17},{0,2,14,15,16},{0,2,15,16,17},{1,2,3,15,16},{1,2,3,15,17},{1,2,3,16,17},{1,2,14,15,16},{1,2,15,16,17},{1,3,15,16,17},{2,3,4,16,17},{2,3,15,16,17}}
  | 1 => {{0,1,2,15,16},{0,1,2,15,17},{0,1,2,16,17},{0,1,2,16,18},{0,1,2,17,18},{0,1,14,15,16},{0,1,15,16,17},{0,1,16,17,18},{0,2,15,16,17},{0,2,16,17,18},{1,2,3,16,17},{1,2,3,16,18},{1,2,3,17,18},{1,2,15,16,17},{1,2,16,17,18},{1,3,16,17,18},{2,3,4,17,18},{2,3,16,17,18}}
  | 2 => {{0,1,2,17,18},{0,1,2,17,19},{0,1,2,18,19},{0,1,16,17,18},{0,1,17,18,19},{0,2,17,18,19},{1,2,3,18,19},{1,2,17,18,19}}
  | _ => {{0,1,2,18,19},{0,1,2,18,20},{0,1,2,19,20},{0,1,17,18,19},{0,1,18,19,20},{0,2,18,19,20},{1,2,3,19,20},{1,2,18,19,20}}

private theorem complete (m : Fin 4) : rows m=catalogue m := by
  fin_cases m <;> decide +kernel

private theorem pairs (m : Fin 4) : ∀ A∈catalogue m,∀ B∈catalogue m,
    ∃ i∈A,∃ j∈B,∃ r : Fin 5,witnesses m i j r := by
  fin_cases m <;> decide +kernel

private theorem table (m : Fin 4) {A B : Finset Nat} (a : A∈rows m) (b : B∈rows m) :
    ∃ i∈A,∃ j∈B,∃ r : Fin 5,witnesses m i j r := by
  rw [complete] at a b
  exact pairs m A a B b

macro "existingCloseLine%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47LongContactPaths
    `Erdos556External.C13Order47LongContactPaths.closeLine))

macro "existingCliqueDetour%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47LongContactPaths
    `Erdos556External.C13Order47LongContactPaths.detour))

private theorem clustered (m : Fin 4) (S : Finset Nat) (size : S.card=5)
    (fits : S⊆Finset.range (len m+1))
    (localGap : ∀ i∈S,∀ j∈S,i<j → ¬(3≤j-i ∧ j-i≤len m+2-threshold (crown m))) :
    S⊆positions m := by
  let p := len m
  let gap := p+3-threshold (crown m)
  have numbers (m : Fin 4) : let p:=len m
      let g:=p+3-threshold (crown m)
      6≤g ∧ p-g<g ∧ p≤g+6 ∧ 10≤p := by fin_cases m <;> decide +kernel
  obtain ⟨gLarge,twice,pBound,pLarge⟩ := numbers m
  have t : threshold (crown m)≤p+2 := (by decide : ∀ m : Fin 4,threshold (crown m)≤len m+2) m
  have step (i j : Nat) (hi : i∈S) (hj : j∈S) : j-i≤2 ∨ gap≤j-i := by
    by_cases near : j-i≤2
    · exact .inl near
    refine .inr ?_
    by_contra! bad
    exact localGap i hi j hj (by omega) ⟨by omega,by dsimp [gap] at bad;omega⟩
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' nonempty
  let b := S.max' nonempty
  have aS : a∈S := Finset.min'_mem _ _
  have bS : b∈S := Finset.max'_mem _ _
  have bBound : b≤p := by
    have h := Finset.mem_range.mp (fits bS)
    omega
  let L := S.filter (fun x=>x≤a+2)
  let R := S\L
  have sub : L⊆S := Finset.filter_subset _ _
  have lNon : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨aS,by omega⟩⟩
  have part : L∪R=S := Finset.union_sdiff_of_subset sub
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ h k=>(Finset.mem_sdiff.mp k).2 h)
  have sum := Finset.card_union_of_disjoint dis
  rw [part,size] at sum
  have lBound : L.card≤3 := by
    have inc : L⊆Finset.Icc a (a+2) := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (sub hx),(Finset.mem_filter.mp hx).2⟩
    exact (Finset.card_le_card inc).trans (by rw [Nat.card_Icc];omega)
  have rNon : R.Nonempty := Finset.card_pos.mp (by omega)
  let u := L.max' lNon
  let v := R.min' rNon
  have uL : u∈L := Finset.max'_mem _ _
  have vR : v∈R := Finset.min'_mem _ _
  have left (x : Nat) (hx : x∈L) : a≤x ∧ x≤u :=
    ⟨Finset.min'_le _ _ (sub hx),Finset.le_max' _ _ hx⟩
  have right (x : Nat) (hx : x∈R) : v≤x ∧ x≤b :=
    ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ (Finset.mem_sdiff.mp hx).1⟩
  have far (x : Nat) (hx : x∈R) : a+gap≤x := by
    obtain ⟨xS,out⟩ := Finset.mem_sdiff.mp hx
    have far : ¬x≤a+2 := fun h=>out (Finset.mem_filter.mpr ⟨xS,h⟩)
    have large := (step a x aS xS).resolve_left (by omega)
    omega
  have bridge : gap≤v-u := by
    have lim : u≤a+2 := (Finset.mem_filter.mp uL).2
    have lower := far v vR
    exact (step u v (sub uL) (Finset.mem_sdiff.mp vR).1).resolve_left (by omega)
  have lCount : L.card≤u+1-a := by
    have c := Finset.card_le_card (s:=L) (t:=Finset.Icc a u) (fun x hx=>Finset.mem_Icc.mpr (left x hx))
    rwa [Nat.card_Icc] at c
  have rCount : R.card≤b+1-v := by
    have c := Finset.card_le_card (s:=R) (t:=Finset.Icc v b) (fun x hx=>Finset.mem_Icc.mpr (right x hx))
    rwa [Nat.card_Icc] at c
  have aU := (left u uL).1
  have vB := (right v vR).2
  have spread : gap+3+a≤b := by omega
  intro x hx
  apply Finset.mem_union.mpr
  by_cases inL : x∈L
  · left
    apply Finset.mem_range.mpr
    have limit : x≤a+2 := (Finset.mem_filter.mp inL).2
    omega
  right
  apply Finset.mem_Icc.mpr
  have inR := Finset.mem_sdiff.mpr ⟨hx,inL⟩
  have farX := far x inR
  have last := (right x inR).2
  have xB := (step x b hx bS).resolve_right (by omega)
  omega

private theorem belongs {n : Nat} {G : Graph n} (T : Triangular G) {mode : Fin 4}
    (length : T.route.length=len mode) (tag : T.a=crown mode) (avoid : ¬G.ContainsCycle 13)
    {z : Fin n} (hz : z∈exterior T) {S : Finset Nat} (sub : S⊆slots T.route z) (size : S.card=5) :
    S∈rows mode := by
  classical
  have along : S⊆Finset.range (len mode+1) := by
    intro i hi
    obtain ⟨j,rfl,_⟩ := (witnessed T.route z i).mp (sub hi)
    exact Finset.mem_range.mpr (by have := j.isLt;omega)
  have localGap (i : Nat) (hi : i∈S) (j : Nat) (hj : j∈S) (_ : i<j) :
      ¬(3≤j-i ∧ j-i≤len mode+2-threshold (crown mode)) := by
    rintro ⟨gap,short⟩
    have outC := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz
    have outP := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz
    have bound := separated T.route outC outP (sub hi) (sub hj) (by omega)
    have tagEq := congrArg threshold tag
    have range : threshold (crown mode)≤len mode+2 :=
      (by decide : ∀ m : Fin 4,threshold (crown m)≤len m+2) mode
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨clustered mode S size along localGap,size⟩,?_⟩
  intro i hi j hj less
  exact ⟨(existingCloseLine%) T avoid hz (sub hi) (sub hj),fun h=> localGap i hi j hj less ⟨by omega,h.2⟩⟩

theorem noReturn {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 4)
    (length : T.route.length=len mode) (tag : T.a=crown mode) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xSlots : 5≤(slots T.route x).card) (ySlots : 5≤(slots T.route y).card)
    (P : On (relation G) (ret mode) x y (↑(exterior T) : Set (Fin n))) : False := by
  obtain ⟨A,subA,szA⟩ := Finset.exists_subset_card_eq xSlots
  obtain ⟨B,subB,szB⟩ := Finset.exists_subset_card_eq ySlots
  obtain ⟨i,hi,j,hj,r,ne,pos,room,total⟩ :=
    table mode (belongs T length tag avoid hx subA szA) (belongs T length tag avoid hy subB szB)
  obtain ⟨i,rfl,linkA⟩ := (witnessed T.route x i).mp (subA hi)
  obtain ⟨j,rfl,linkB⟩ := (witnessed T.route y j).mp (subB hj)
  obtain ⟨Q⟩ := (existingCliqueDetour%) T i j ne pos (tag.symm ▸ room)
  have apart : Disjoint (Set.range T.route.route.path.vertex∪Set.range T.vertices)
      (↑(exterior T) : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z inside hz
    rcases inside with atLine|atCrown
    · exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz atLine
    exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz atCrown
  let reverse : On (relation G) (ret mode) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun k=>P.contained (Fin.rev k)⟩
  have size : ((T.route.length-C13Order45ChordRoutes.distance i.val j.val)+2+r.val)+1+ret mode+1=13 := by
    omega
  exact avoid (size ▸ closes G (connect Q reverse apart ((relation G).symmetric linkB)) linkA)

#print axioms noReturn
end Erdos556External.C13Order48To49LongContactPaths
