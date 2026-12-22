module
public meta import Lean.PrivateName
import all C13CliqueSixOffContacts

/-! Christian Hissibini, private. Two heavy boundary rows force a
shorter return except for a small list. Partition that list to bound
the total excess of attachments to the actual return by four. -/
namespace Erdos556External.C13SixFourExcess

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSixOffRows
open C13CliqueSixOffContacts C13CliqueSixBandPaths C13CliqueSixBandCertificates
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "heavyRowFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixOffContacts name.getId))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private def shapeCode (a : Fin 13) : Finset (Fin 8) :=
  ![{0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 5, 6}, {0, 1, 5, 7}, {0, 1, 6, 7}, {0, 2, 6, 7}, {0, 4, 5, 6}, {0, 5, 6, 7}, {1, 2, 3, 7}, {1, 2, 6, 7}, {1, 5, 6, 7}, {0, 1, 2, 6, 7}, {0, 1, 5, 6, 7}] a

private def words : Array (List Nat) :=
  #[
    [],
    [0, 1, 8, 2, 9, 6, 7],
    [0, 1, 9, 2, 8, 6, 7],
    [0, 8, 1, 9, 5, 6, 7],
    [0, 1, 2, 8, 6, 5, 9, 7],
    [0, 1, 2, 8, 6, 9, 7],
    [0, 1, 8, 2, 3, 9, 7],
    [0, 8, 2, 1, 9, 6, 7],
    [0, 8, 1, 2, 9, 6, 7],
    [0, 9, 1, 8, 5, 6, 7],
    [0, 1, 8, 5, 9, 6, 7],
    [0, 1, 8, 6, 5, 9, 7],
    [0, 1, 8, 5, 6, 9, 7],
    [0, 1, 8, 5, 4, 9, 6, 7],
    [0, 8, 1, 2, 3, 9, 7],
    [0, 1, 2, 9, 6, 5, 8, 7],
    [0, 1, 2, 9, 6, 8, 7],
    [0, 9, 2, 1, 8, 6, 7],
    [0, 1, 9, 5, 6, 8, 7],
    [0, 9, 4, 5, 6, 8, 7],
    [0, 1, 9, 5, 4, 8, 6, 7],
    [0, 8, 4, 5, 6, 9, 7],
    [0, 8, 4, 5, 9, 6, 7],
    [0, 1, 9, 6, 5, 8, 7],
    [0, 8, 5, 4, 9, 6, 7],
    [0, 1, 8, 3, 2, 9, 7],
    [0, 9, 1, 2, 3, 8, 7],
    [0, 1, 2, 8, 3, 9, 7]
  ]

private def lookup : Array (Array Nat) :=
  #[
    #[1, 2, 3, 4, 5, 5, 0, 4, 6, 5, 4, 5, 4],
    #[1, 0, 3, 3, 7, 1, 0, 0, 6, 1, 3, 1, 3],
    #[8, 9, 10, 11, 12, 12, 13, 12, 14, 12, 12, 12, 12],
    #[15, 9, 10, 3, 12, 15, 13, 12, 14, 15, 12, 15, 12],
    #[16, 17, 18, 11, 0, 16, 19, 11, 14, 16, 11, 16, 11],
    #[16, 2, 18, 4, 5, 5, 19, 4, 2, 5, 4, 5, 4],
    #[0, 0, 20, 20, 21, 21, 22, 21, 0, 21, 20, 21, 20],
    #[15, 0, 18, 18, 23, 15, 24, 0, 0, 15, 18, 15, 18],
    #[1, 25, 26, 26, 26, 1, 0, 0, 27, 1, 0, 1, 26],
    #[16, 2, 18, 4, 5, 5, 19, 4, 6, 5, 4, 5, 4],
    #[15, 9, 10, 11, 12, 15, 13, 12, 0, 15, 12, 15, 12],
    #[16, 2, 18, 4, 5, 5, 19, 4, 6, 5, 4, 5, 4],
    #[15, 9, 10, 11, 12, 15, 13, 12, 14, 15, 12, 15, 12]
  ]

private def proofWord (a b : Fin 13) : List Nat :=
  words[((lookup[a.val]?.getD #[])[b.val]?.getD 0)]?.getD []

private def group (a : Fin 13) : Bool := a.val==0 || a.val==1 || a.val==4 || a.val==8

private theorem dictionary_cover : ∀ g : Fin 4, ∀ i : Fin (arity g),∃ a : Fin 13,dictionary g i=shapeCode a := by
  decide +kernel

private theorem parent_cover : ∀ a : Fin 13,∃ g : Fin 4,shapeCode a⊆parent g := by decide +kernel

private theorem certificates : ∀ a b : Fin 13,
    (group a=group b → a=b) ∧ (shapeCode a).card<5 ∧ (shapeCode b).card<5 ∨
      certificate (![shapeCode a,shapeCode b] : Fin 2→Finset (Fin 8)) (proofWord a b) := by decide +kernel

private theorem in_dictionary (M : Shortest G f 6) (long : 11≤M.length) {x : Fin n}
    (out : x∉Set.range f) (off : x∉Set.range M.route.path.vertex) (many : 4≤(slots M x).card) :
    ∃ a : Fin 13, row M x=shapeCode a ∧ (row M x).card=(slots M x).card := by
  obtain ⟨g,pattern⟩ := shape M long out off many
  obtain ⟨sub,count⟩ := (heavyRowFact% Erdos556External.C13CliqueSixOffContacts.exact_shape) M long pattern
  obtain ⟨i,identified⟩ := find_code sub (by omega)
  obtain ⟨a,listed⟩ := dictionary_cover g i
  exact ⟨a,identified.symm.trans listed,count⟩

private theorem actual_pair (M : Shortest G f 6) (long : 11≤M.length)
    {x y : Fin n} (ne : x≠y) (outX : x∉Set.range f) (outY : y∉Set.range f)
    (offX : x∉Set.range M.route.path.vertex) (offY : y∉Set.range M.route.path.vertex)
    {a b : Fin 13} (atX : row M x=shapeCode a) (atY : row M y=shapeCode b) :
    (group a=group b → a=b) ∧ (shapeCode a).card<5 ∧ (shapeCode b).card<5 := by
  rcases certificates a b with good|short
  · exact good
  let w : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp [ne,ne.symm] at same ⊢⟩
  have inside (i : Fin 2) : (![shapeCode a,shapeCode b] : Fin 2→Finset (Fin 8)) i⊆row M (w i) := by
    fin_cases i
    · exact atX.symm.le
    exact atY.symm.le
  exact ((heavyRowFact% Erdos556External.C13CliqueSixOffContacts.use_word) M long w
    (fun i=>by fin_cases i;exact outX;exact outY) (fun i=>by fin_cases i;exact offX;exact offY)
    _ inside _ short).elim

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    (∑ x∈W,(slots M x).card)≤3*W.card+4 := by
  classical
  let A := W.filter (fun x=>4≤(slots M x).card)
  let B := W.filter (fun x=>5≤(slots M x).card)
  have witness (x : Fin n) (hx : x∈A) : ∃ a : Fin 13,row M x=shapeCode a ∧ (row M x).card=(slots M x).card := by
    obtain ⟨xW,large⟩ := Finset.mem_filter.mp hx
    exact in_dictionary M long (out x xW) (off x xW) large
  let code (x : Fin n) : Fin 13 := if hx : x∈A then Classical.choose (witness x hx) else 0
  have named (x : Fin n) (hx : x∈A) : row M x=shapeCode (code x) ∧ (row M x).card=(slots M x).card := by
    simpa [code,hx] using Classical.choose_spec (witness x hx)
  have pair (x y : Fin n) (hx : x∈A) (hy : y∈A) (ne : x≠y) :
      (group (code x)=group (code y) → code x=code y) ∧
        (shapeCode (code x)).card<5 ∧ (shapeCode (code y)).card<5 := by
    have xW := (Finset.mem_filter.mp hx).1
    have yW := (Finset.mem_filter.mp hy).1
    exact actual_pair M long ne (out x xW) (out y yW) (off x xW) (off y yW) (named x hx).1 (named y hy).1
  let S (b : Bool) := A.filter (fun x=>group (code x)=b)
  have two (b : Bool) : (S b).card≤2 := by
    by_cases none : S b=∅
    · simp [none]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr none
    obtain ⟨g,inside⟩ := parent_cover (code x)
    have sub : S b⊆(heavyRowFact% Erdos556External.C13CliqueSixOffContacts.grouped) M W g := by
      intro y hy
      obtain ⟨xA,gx⟩ := Finset.mem_filter.mp hx
      obtain ⟨yA,gy⟩ := Finset.mem_filter.mp hy
      have shared : code x=code y := by
        by_cases same : x=y
        · rw [same]
        exact (pair x y xA yA same).1 (gx.trans gy.symm)
      obtain ⟨yW,large⟩ := Finset.mem_filter.mp yA
      obtain ⟨rowY,degree⟩ := named y yA
      have included : row M y⊆parent g := by rw [rowY,←shared];exact inside
      exact Finset.mem_filter.mpr ⟨yW,by omega,included⟩
    exact (Finset.card_le_card sub).trans
      ((heavyRowFact% Erdos556External.C13CliqueSixOffContacts.capped) M long W out off g)
  have total : (S true).card+(S false).card=A.card := by
    have h := Finset.card_filter_add_card_filter_not (s:=A) (fun x=>group (code x)=true)
    simpa [S,Bool.not_eq_true] using h
  have both : A.card+B.card≤4 := by
    by_cases large : B.Nonempty
    · obtain ⟨x,hx⟩ := large
      have hB := Finset.mem_filter.mp hx
      have xA : x∈A := Finset.mem_filter.mpr ⟨hB.1,by omega⟩
      have one : A.card≤1 := by
        apply Finset.card_le_one.mpr
        have each (y : Fin n) (hy : y∈A) : x=y := by
          by_contra diff
          have low := (pair x y xA hy diff).2.1
          have ⟨label,number⟩ := named x xA
          rw [←label,number] at low
          omega
        exact fun y hy z hz=>(each y hy).symm.trans (each z hz)
      have sub : B⊆A := by
        intro y hy
        obtain ⟨mem,has⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨mem,by omega⟩
      have included := Finset.card_le_card sub
      omega
    have gone : B=∅ := Finset.not_nonempty_iff_eq_empty.mp large
    have zero : B.card=0 := by simp [gone]
    have l := two true
    have r := two false
    omega
  have point (x : Fin n) (hx : x∈W) : (slots M x).card≤3+(if 4≤(slots M x).card then 1 else 0)+
      (if 5≤(slots M x).card then 1 else 0) := by
    have cap := at_most_five M long (out x hx) (off x hx)
    split <;> split <;> omega
  have pay := Finset.sum_le_sum (s:=W) point
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at pay
  change _≤W.card*3+A.card+B.card at pay
  omega

#print axioms paid
end Erdos556External.C13SixFourExcess
