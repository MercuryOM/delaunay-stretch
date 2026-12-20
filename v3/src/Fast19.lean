import Lean19J
open DT.Lean19J
namespace DT.Fast19
abbrev Mat (n m : ℕ) := Vector (Vector ℤ m) n
abbrev Buf (a b c : ℕ) := Vector (Mat (b+1) (c+1)) (a+1)
@[noinline] def cache2 {n m : ℕ} (f : Fin n → Fin m → ℤ) : Mat n m :=
  Vector.ofFn fun i => Vector.ofFn (f i)
@[noinline] def cache3 {a b c : ℕ} (t : Tensor3 a b c) : Buf a b c :=
  Vector.ofFn fun i => cache2 (t i)
def get2 {n m : ℕ} (v : Mat n m) (i : Fin n) (j : Fin m) := (v.get i).get j
def get3 {a b c : ℕ} (v : Buf a b c) : Tensor3 a b c :=
  fun i => get2 (v.get i)
@[simp] theorem cache2_eq {n m : ℕ} (f : Fin n → Fin m → ℤ) : get2 (cache2 f) = f := by
  funext i j
  simp [cache2,get2,Vector.get]
  rfl
@[simp] theorem cache3_eq {a b c : ℕ} (t : Tensor3 a b c) : get3 (cache3 t) = t := by
  funext i j k
  simp [cache3,get3,cache2,get2,Vector.get]
  rfl
def input : Buf 8 9 9 :=
  let t := cache3 (a:=9) (b:=9) (c:=9) (fun i j k => DT.Lean17J.profCoefAt i.1 j.1 k.1)
  let a := cache2 matDiff
  let b := cache2 matVal
  let u := cache3 (actAxis0 (get2 a) (get3 t))
  let v := cache3 (actAxis1 (get2 b) (get3 u))
  cache3 (actAxis2 (get2 b) (get3 v))
theorem input_eq : get3 input = initCoef := by simp [input,initCoef]
def half {n0 n1 n2 : ℕ} (a : Fin 3) (b : Bool)
    (c : Buf n0 n1 n2) : Buf n0 n1 n2 :=
  match a with
  | ⟨0, _⟩ => cache3 (actAxis0 (get2 (cache2 (if b then rightMat n0 else leftMat n0))) (get3 c))
  | ⟨1, _⟩ => cache3 (actAxis1 (get2 (cache2 (if b then rightMat n1 else leftMat n1))) (get3 c))
  | ⟨2, _⟩ => cache3 (actAxis2 (get2 (cache2 (if b then rightMat n2 else leftMat n2))) (get3 c))
theorem half_eq {n0 n1 n2 : ℕ} (a : Fin 3) (b : Bool)
    (c : Buf n0 n1 n2) : get3 (half a b c) = subdivAxis a b (get3 c) := by
  fin_cases a <;> simp [half,subdivAxis]
def checkFast (depth : ℕ) (c : Buf 8 9 9) : CyclicTree → Bool
  | .leaf => allNonneg3 (get3 c)
  | .split l r =>
      let a : Fin 3 := ⟨depth % 3, Nat.mod_lt depth (by decide)⟩
      checkFast (depth + 1) (half a false c) l &&
        checkFast (depth + 1) (half a true c) r
theorem check_eq (depth : ℕ) (c : Buf 8 9 9) (t : CyclicTree) :
    checkFast depth c t = checkTreeCyclic depth (get3 c) t := by
  induction t generalizing depth c with
  | leaf => rfl
  | split l r ih jh => simp only [checkFast, checkTreeCyclic,half_eq,ih,jh]
theorem ok (t : CyclicTree) (h : checkFast 0 input t = true) : DT.Turn.DerivativeBox :=
  derivativeBox_of_certTreeCyclic t (by rwa [check_eq,input_eq] at h)
#print axioms ok
end DT.Fast19
