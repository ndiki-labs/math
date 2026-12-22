module
public meta import Lean.PrivateName
import all C13DefectPacking

/-! Christian Hissibini, private. Shrink a dense bipartite cut
while keeping prescribed endpoints and charging every necessary
deletion of a row or column to an actual missing edge. -/
namespace Erdos556External.OddHFSCutPruning

open RamseyC9
set_option autoImplicit false

macro "oddHFSCutDefect%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))

noncomputable def holes {n : Nat} (G : Graph n) (A B : Finset (Fin n)) : Finset (Fin n×Fin n) :=
  (oddHFSCutDefect% Erdos556External.C13DefectPacking.missingPairs) G A B

theorem hole_iff {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y : Fin n} :
    (x,y)∈holes G A B ↔ x∈A ∧ y∈B ∧ ¬G.Adj x y :=
  (oddHFSCutDefect% Erdos556External.C13DefectPacking.pair_spec)

theorem mono {n : Nat} (G : Graph n) {A B A' B' : Finset (Fin n)} (ha : A'⊆A) (hb : B'⊆B) :
    holes G A' B'⊆holes G A B := by
  rintro ⟨u,v⟩ mem
  obtain ⟨hu,hv,absent⟩ := hole_iff.mp mem
  exact hole_iff.mpr ⟨ha hu,hb hv,absent⟩

private theorem drops {n : Nat} (G : Graph n) {A B A' B' : Finset (Fin n)}
    (ha : A'⊆A) (hb : B'⊆B) {p : Fin n×Fin n} (mem : p∈holes G A B)
    (removed : p.1∉A' ∨ p.2∉B') :
    (holes G A' B').card+1≤(holes G A B).card := by
  classical
  have absent : p∉holes G A' B' := by
    rcases p with ⟨x,y⟩
    intro found
    exact removed.elim (fun no=>no (hole_iff.mp found).1) (fun no=>no (hole_iff.mp found).2.1)
  have incl : holes G A' B'⊆(holes G A B).erase p :=
    fun q h=>Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ h),mono G ha hb h⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_erase_of_mem mem] at bound
  have positive := Finset.card_pos.mpr (show (holes G A B).Nonempty from ⟨p,mem⟩)
  omega

theorem right {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (k : Nat) (atLeast : 2≤k)
    (room : k≤B.card) (credit : (holes G A B).card+2≤B.card) :
    ∃ B'⊆B,B'.card=k ∧ (holes G A B').card≤(k-2) := by
  classical
  by_cases exactSize : B.card=k
  · exact ⟨B,Finset.Subset.refl _,exactSize,by omega⟩
  obtain ⟨b,hb,keep⟩ : ∃ b∈B,(holes G A (B.erase b)).card+2≤(B.erase b).card := by
    by_cases mild : (holes G A B).card≤(k-2)
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<B.card by omega)
      have bound := Finset.card_le_card (mono G (Finset.Subset.refl A) (Finset.erase_subset b B))
      refine ⟨b,hb,?_⟩
      rw [Finset.card_erase_of_mem hb]
      omega
    obtain ⟨⟨a,b⟩,miss⟩ := Finset.card_pos.mp (show 0<(holes G A B).card by omega)
    have hb := (hole_iff.mp miss).2.1
    have lost := drops G (Finset.Subset.refl A) (Finset.erase_subset b B) miss
      (Or.inr (Finset.notMem_erase b B))
    refine ⟨b,hb,?_⟩
    rw [Finset.card_erase_of_mem hb]
    omega
  have smaller : (B.erase b).card=B.card-1 := Finset.card_erase_of_mem hb
  obtain ⟨C,sub,size,cap⟩ := right G A (B.erase b) k atLeast (by omega) keep
  exact ⟨C,sub.trans (Finset.erase_subset b B),size,cap⟩
termination_by B.card
decreasing_by omega

theorem balanced {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (k : Nat) (atLeast : 3≤k)
    (room : k≤A.card) (equal : A.card=B.card) (credit : (holes G A B).card+2≤A.card)
    (x y : Fin n) (hx : x∈A) (hy : y∈B) :
    ∃ A'⊆A,∃ B'⊆B,A'.card=k ∧ B'.card=k ∧ x∈A' ∧ y∈B' ∧ (holes G A' B').card≤(k-2) := by
  classical
  by_cases known : A.card=k
  · exact ⟨A,Finset.Subset.refl _,B,Finset.Subset.refl _,known,equal.symm.trans known,hx,hy,by omega⟩
  have choose (S : Finset (Fin n)) (z : Fin n) (hz : z∈S) (enough : k≤S.card) :
      ∃ w∈S,w≠z := by
    have eq := Finset.card_erase_of_mem hz
    obtain ⟨w,h⟩ := Finset.card_pos.mp (show 0<(S.erase z).card by omega)
    exact ⟨w,(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1⟩
  have candidate : ∃ a∈A,∃ b∈B,a≠x ∧ b≠y ∧
      (holes G (A.erase a) (B.erase b)).card+2≤(A.erase a).card := by
    by_cases mild : (holes G A B).card≤(k-2)
    · obtain ⟨a,ha,ax⟩ := choose A x hx room
      obtain ⟨b,hb,by_⟩ := choose B y hy (by omega)
      have bound := Finset.card_le_card (mono G (Finset.erase_subset a A) (Finset.erase_subset b B))
      refine ⟨a,ha,b,hb,ax,by_,?_⟩
      rw [Finset.card_erase_of_mem ha]
      omega
    have many : 1<(holes G A B).card := by omega
    have diff : ∃ p∈holes G A B,p≠(x,y) := by
      obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp many
      by_cases eq : p=(x,y)
      · exact ⟨q,hq,fun same=>ne (eq.trans same.symm)⟩
      exact ⟨p,hp,eq⟩
    obtain ⟨⟨u,v⟩,miss,ne⟩ := diff
    obtain ⟨hu,hv,_⟩ := hole_iff.mp miss
    by_cases ux : u=x
    · have vy : v≠y := fun eq=>ne (Prod.ext ux eq)
      obtain ⟨a,ha,ax⟩ := choose A x hx room
      have lost := drops G (Finset.erase_subset a A) (Finset.erase_subset v B) miss
        (Or.inr (Finset.notMem_erase v B))
      refine ⟨a,ha,v,hv,ax,vy,?_⟩
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b,hb,by_⟩ := choose B y hy (by omega)
    have lost := drops G (Finset.erase_subset u A) (Finset.erase_subset b B) miss
      (Or.inl (Finset.notMem_erase u A))
    refine ⟨u,hu,b,hb,ux,by_,?_⟩
    rw [Finset.card_erase_of_mem hu]
    omega
  obtain ⟨a,ha,b,hb,ax,by_,still⟩ := candidate
  have an := Finset.card_erase_of_mem ha
  have bn := Finset.card_erase_of_mem hb
  obtain ⟨A',asub,B',bsub,af,bf,xf,yf,fit⟩ := balanced G (A.erase a) (B.erase b) k atLeast
    (by omega) (by omega) still x y (Finset.mem_erase.mpr ⟨ax.symm,hx⟩) (Finset.mem_erase.mpr ⟨by_.symm,hy⟩)
  exact ⟨A',asub.trans (Finset.erase_subset a A),B',bsub.trans (Finset.erase_subset b B),af,bf,xf,yf,fit⟩
termination_by A.card
decreasing_by omega

#print axioms right
#print axioms balanced
end Erdos556External.OddHFSCutPruning
