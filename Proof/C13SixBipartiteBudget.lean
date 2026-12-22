module
public meta import Lean.PrivateName
import all C13SixGoodCutBudget
import all C13CliqueSevenNonBipartite

/-! Christian Hissibini, private. At order 47, the dense exterior
of the shortest return forces a real bipartition with two large sets
of good vertices. The loss from one shore pays the return ledger. -/
namespace Erdos556External.C13SixBipartiteBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13SixGoodCut C13SixGoodCutContacts C13BipartiteDefects
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixOffRows
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "splitExteriorSix%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

private theorem room_of_deficit : ∀ a : Fin 30, 200≤a.val*(29-a.val) →
    let b := 29-a.val
    let t := (b-6)/2
    let s := (a.val-6)/2
    let d := a.val*b-200
    let u := a.val-d/(t+1)
    let v := b-d/(s+1)
    max 6 (s+2)≤u ∧ max 6 (t+2)≤v ∧ 6≤b-2*t ∧ 6≤a.val-2*s ∧ 12≤min u v := by decide +kernel

private theorem cross {n : Nat} (G : Graph n) {A B W : Finset (Fin n)}
    (dis : Disjoint A B) (cover : A∪B=W)
    (left : ∀ x∈A,∀ y∈A,G.adj x y≠true) (right : ∀ x∈B,∀ y∈B,G.adj x y≠true) :
    G.edgeCountIn W.toList=directed G A B := by
  have zero (S : Finset (Fin n)) (quiet : ∀ x∈S,∀ y∈S,G.adj x y≠true) :
      G.edgeCountIn S.toList=0 := by
    have eq : directed G S S=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      exact Finset.sum_eq_zero (fun y hy=>by simp [quiet x hx y hy])
    rw [diagonal] at eq
    omega
  have count := (splitExteriorSix%) G A B dis
  rwa [cover,zero A left,zero B right,Nat.zero_add] at count

theorem paid {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n)) (size : W.card=29)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) (dense : 200≤G.edgeCountIn W.toList) :
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+12≤4*W.card+9 := by
  classical
  let tag : Fin W.card ↪ Fin n :=
    ⟨fun i=>(W.equivFin.symm i).val,fun _ _ eq=>W.equivFin.symm.injective (Subtype.ext eq)⟩
  have tagMem (i : Fin W.card) : tag i∈W := (W.equivFin.symm i).property
  have tagOnto (x : Fin n) (hx : x∈W) : ∃ i,tag i=x :=
    ⟨W.equivFin ⟨x,hx⟩,congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,hx⟩)⟩
  let F := G.induced tag tag.injective
  have money : F.edgeCount=G.edgeCountIn W.toList := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced tag tag.injective]
    apply G.edgeCountIn_perm
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) W.nodup_toList).mpr
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    exact fun x=>⟨fun ⟨i,eq⟩=>eq ▸ tagMem i,tagOnto x⟩
  have bip : (relation F).Bipartite := by
    by_contra notBip
    have avoidF : ¬F.ContainsCycle 13 := by
      rintro ⟨w,inj,edges⟩
      exact avoid ⟨tag∘w,tag.injective.comp inj,edges⟩
    have limit := C13CliqueSevenNonBipartite.paid F (by omega) (by omega) notBip avoidF
    rw [money,size] at limit
    have eq : C13CliqueSevenNonBipartite.cap 29=197 := by decide +kernel
    omega
  obtain ⟨p,proper⟩ := bip
  let A := (side p true).map tag
  let B := (side p false).map tag
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,eq'⟩ := Finset.mem_map.mp hy
    have ij := tag.injective (eq.trans eq'.symm)
    subst j
    have a := (member p true i).mp hi
    have b := (member p false i).mp hj
    simp [a] at b
  have cover : A∪B=W := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro (h|h)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact tagMem i
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact tagMem i
    intro hx
    obtain ⟨i,rfl⟩ := tagOnto x hx
    cases eq : p i
    · exact Or.inr (Finset.mem_map.mpr ⟨i,(member p false i).mpr eq,rfl⟩)
    exact Or.inl (Finset.mem_map.mpr ⟨i,(member p true i).mpr eq,rfl⟩)
  have quiet (c : Bool) : ∀ x∈(side p c).map tag,∀ y∈(side p c).map tag,G.adj x y≠true := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact independent (relation F) p proper c i hi j hj e
  have edges := cross G apart cover (quiet true) (quiet false)
  have upper : directed G A B≤A.card*B.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=A) (fun x (_ : x∈A)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) B))).trans_eq (by simp)
  have width := Finset.card_union_of_disjoint apart
  rw [cover,size] at width
  have eqB : B.card=29-A.card := by omega
  let t := ((29-A.card)-6)/2
  let s := (A.card-6)/2
  let d := A.card*B.card-200
  have equal : totalDefect G B A=totalDefect G A B := by
    unfold totalDefect
    rw [symmetric G B A,Nat.mul_comm B.card]
  have fewer : totalDefect G A B≤d := by
    unfold totalDefect d
    exact Nat.sub_le_sub_left (edges ▸ dense) _
  have width200 : 200≤A.card*(29-A.card) := by rw [←eqB];omega
  have bound := room_of_deficit ⟨A.card,by omega⟩ width200
  have left : A.card-d/(t+1)≤(kept G A B t).card := by
    have found := C13SixGoodCut.size G A B t
    exact (Nat.sub_le_sub_left (Nat.div_le_div_right fewer) _).trans found
  have right : B.card-d/(s+1)≤(kept G B A s).card := by
    have found := C13SixGoodCut.size G B A s
    rw [equal] at found
    exact (Nat.sub_le_sub_left (Nat.div_le_div_right fewer) _).trans found
  simp only [Fin.val_mk] at bound
  change max 6 (s+2)≤A.card-(A.card*(29-A.card)-200)/(t+1) ∧
    max 6 (t+2)≤(29-A.card)-(A.card*(29-A.card)-200)/(s+1) ∧
    6≤(29-A.card)-2*t ∧ 6≤A.card-2*s ∧
    12≤min (A.card-(A.card*(29-A.card)-200)/(t+1))
      ((29-A.card)-(A.card*(29-A.card)-200)/(s+1)) at bound
  rw [←eqB] at bound
  obtain ⟨lRoom,rRoom,lPair,rPair,big⟩ := bound
  let C : Cut G W := ⟨A,B,apart,cover,t,s,lRoom.trans left,rRoom.trans right,lPair,rPair⟩
  have paid := C13SixGoodCutBudget.opposite_shores C M long out off avoid
  have minGood := big.trans (min_le_min left right)
  change (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+
    min (kept G A B t).card (kept G B A s).card≤4*W.card+9 at paid
  omega

#print axioms paid
end Erdos556External.C13SixBipartiteBudget
