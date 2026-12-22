module
public meta import Lean.PrivateName
import all C13CliqueSixWeightedBlocks
import all C13CliqueNineShortBudget
import all C13CliqueEightAnchors
import all C13CliqueNineLongBudget

/-! Christian Hissibini, private. The actual short-return branch at a
six-clique is excluded by charging large exterior blocks to unmarked vertices. -/
namespace Erdos556External.C13CliqueSixShortBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueNineShortBudget C13CliqueSixWeightedBlocks C13CliqueSixMarkedRim
open C12ShortCircumference (relation edge_count)
open C13PartitionEdgeLedger (symmetric)
open C12RostaFrame (Rim)
open RamseyC9 (cycleStep)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "extendSix%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors
    `Erdos556External.C13CliqueEightAnchors.extend))
macro "oldSix%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors
    `Erdos556External.C13CliqueEightAnchors.extend_old))
macro "lastSix%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors
    `Erdos556External.C13CliqueEightAnchors.extend_last))
macro "splitSixShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

theorem att_cap {n : Nat} (G : Graph n) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    {x : Fin n} (outside : x∉Set.range f) : (attachments G f x).card≤5 := by
  classical
  by_contra! all
  have size : (attachments G f x).card=Fintype.card (Fin 6) := by
    have h := Finset.card_le_univ (attachments G f x)
    rw [Fintype.card_fin] at h ⊢
    omega
  have full := Finset.eq_univ_of_card _ size
  have adjacent (i : Fin 6) : G.adj x (f i)=true := attached (by rw [full];exact Finset.mem_univ _)
  let g := (extendSix%) f x outside
  apply noSeven
  refine ⟨g,?_⟩
  intro a b ne
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast b => simp only [g,lastSix%,oldSix%];exact adjacent b
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp only [g,oldSix%,lastSix%];exact (G.symm _ _).trans (adjacent a)
    | cast b =>
      simp only [g,oldSix%]
      exact clique a b (fun eq=>ne (congrArg Fin.castSucc eq))

private def cap (r s : Nat) : Nat :=
  if s≤3 then 3*(r-1) else 4*(r-1)+2*(s-1)

private theorem gap : ∀ n : Fin 50,38≤n.val → ∀ s : Fin 44,s.val≤n.val-6 →
    15+5*(n.val-6)+cap (n.val-6) s.val<C13OddRimBudget.manuscriptFloor n.val+4*s.val := by decide +kernel

private theorem interior {n : Nat} (G : Graph n) (f : Fin 6 ↪ Fin n) (S : Finset (Fin n))
    (outside : ∀ x∈S,x∉Set.range f) (two : (relation G).IsTwoConnected)
    (noLong : ¬∃ k,6≤k ∧ Nonempty (Route G f k)) :
    G.edgeCountIn S.toList≤cap S.card (S.filter (fun x=>(attachments G f x).card<2)).card := by
  classical
  let e := S.equivFin.symm
  let g : Fin S.card ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
  have inS (i : Fin S.card) : g i∈S := (e i).property
  let F := relation (G.induced g g.injective)
  let mark (i : Fin S.card) := 2≤(attachments G f (g i)).card
  have order : ((List.finRange S.card).map g).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map g.injective) S.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    refine ⟨fun ⟨i,h⟩=>h ▸ inS i,?_⟩
    intro hx
    refine ⟨S.equivFin ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)
  have count := G.edgeCountIn_induced g g.injective (List.finRange S.card)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at count
  rw [←count,←edge_count]
  have markSet : (light mark).map g=S.filter (fun x=>(attachments G f x).card<2) := by
    ext x
    simp only [light,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨inS i,Nat.lt_of_not_ge hi⟩
    intro hx
    let i := S.equivFin ⟨x,hx.1⟩
    have val : g i=x := congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx.1⟩)
    refine ⟨i,?_,val⟩
    unfold mark
    rw [val]
    exact Nat.not_le_of_lt hx.2
  have markCount : (light mark).card=(S.filter (fun x=>(attachments G f x).card<2)).card :=
    (Finset.card_map g).symm.trans (congrArg Finset.card markSet)
  have free : Free F mark := by
    rintro k large x y hx hy ⟨P⟩
    have live : 0<(attachments G f (g y)).card := by change 2≤(attachments G f (g y)).card at hy;omega
    obtain ⟨a,b,ne,first,last⟩ := distinct_labels hx live
    let physical : (relation G).SimplePath k (g x) (g y) :=
      ⟨g∘P.vertex,g.injective.comp P.injective,congrArg g P.first,congrArg g P.last,P.consecutive⟩
    exact noLong ⟨k,large,⟨⟨g x,g y,a,b,ne,first,last,physical,fun i=>outside _ (inS (P.vertex i))⟩⟩⟩
  have short : ¬F.HasCycleAtLeast 11 := by
    rintro ⟨k,large,w,once,links⟩
    let R : Rim G k := ⟨⟨g∘w,g.injective.comp once⟩,fun i j eq=>by
      have next : cycleStep i 1=j := Fin.ext eq.symm
      have edge := links i
      rw [next] at edge
      exact edge⟩
    have exterior : Disjoint (Set.range R.vertices) (Set.range f) := Set.disjoint_left.mpr (by
      rintro _ ⟨i,rfl⟩ touch
      exact outside _ (inS (w i)) touch)
    exact noLong (C13CliqueCycleRoutes.route G f (by decide) two R (by omega) (by omega) exterior)
  change F.edgeCount≤cap S.card _
  rw [←markCount]
  unfold cap
  split
  · exact few F mark free short (by assumption)
  exact paid F mark free short

theorem excludes {n : Nat} (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (noLong : ¬∃ k,6≤k ∧ Nonempty (Route G f k)) : False := by
  classical
  let K := cliqueSet f
  let R := Kᶜ
  let L := R.filter (fun x=>(attachments G f x).card<2)
  have kSize : K.card=6 := by simp [K,cliqueSet]
  have rSize : R.card=n-6 := by simp [R,Finset.card_compl,kSize]
  have outside (x : Fin n) (hx : x∈R) : x∉Set.range f := by simpa [R,K,in_clique] using hx
  have lRoom : L.card≤R.card := Finset.card_le_card (Finset.filter_subset _ _)
  have bill := interior G f R outside two noLong
  change G.edgeCountIn R.toList≤cap R.card L.card at bill
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have setSplit : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (splitSixShort%) G K R setSplit
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R,clique_cut G f R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  rw [all] at full
  have point (x : Fin n) (hx : x∈R) :
      (attachments G f x).card+(if (attachments G f x).card<2 then 4 else 0)≤5 := by
    have cap := att_cap G f clique noSeven (outside x hx)
    split <;> omega
  have cost := Finset.sum_le_sum (s:=R) point
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at cost
  change (∑ x∈R,(attachments G f x).card)+L.card*4≤R.card*5 at cost
  have numeric := gap ⟨n,by omega⟩ lo ⟨L.card,by omega⟩ (show L.card≤n-6 by omega)
  change 15+5*(n-6)+cap (n-6) L.card<C13OddRimBudget.manuscriptFloor n+4*L.card at numeric
  rw [←rSize] at numeric
  omega

#print axioms excludes
end Erdos556External.C13CliqueSixShortBudget
