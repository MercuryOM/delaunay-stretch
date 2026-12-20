import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace DT.Lean24B

/-- 从打包自然数 `x` 的第 `p` 个槽位读取 `w0` 位无符号整数。 -/
def get (x p w0 : ℕ) : ℕ := (x / 2 ^ (p * w0)) % 2 ^ w0

/-- 三维坐标 `(i, j, k)`（范围 `0..a`, `0..b`, `0..c`）的一维行主序地址。 -/
def addr (b c i j k : ℕ) : ℕ := i * ((b + 1) * (c + 1)) + j * (c + 1) + k

/-- 递归幂级数求和：按步长 `stride` 位以霍纳方式计算 `∑_{j < n} F j * (2 ^ stride) ^ j`。 -/
def powSum : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, _, _ => 0
  | n + 1, F, stride => F 0 + powSum n (fun j => F (j + 1)) stride * (2 : ℤ) ^ stride

/-- `powSum` 与有限求和 `∑ i : Fin n, F i.val * ((2 : ℤ) ^ stride) ^ i.val` 的通用等价。 -/
theorem powSum_eq_sum (n : ℕ) (F : ℕ → ℤ) (stride : ℕ) :
    powSum n F stride = ∑ i : Fin n, F i.val * ((2 : ℤ) ^ stride) ^ i.val := by
  induction n generalizing F with
  | zero => simp [powSum]
  | succ n ih =>
    rw [powSum, Fin.sum_univ_succ, ih (fun j => F (j + 1)), Finset.sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    ring

/-- 三层嵌套 `powSum` 版本的打包函数（直观规范层）。 -/
def liftPackPowSum (a b c w0 w x : ℕ) (off : ℤ) : ℤ :=
  powSum (a + 1) (fun i =>
    powSum (b + 1) (fun j =>
      powSum (c + 1) (fun k =>
        ((get x (addr b c i j k) w0 : ℤ) - off) * (Nat.choose c k : ℤ))
        w * (Nat.choose b j : ℤ))
      ((c + 1) * w) * (Nat.choose a i : ℤ))
    ((b + 1) * (c + 1) * w)

/-- 三层嵌套 `powSum` 展开为三重有限求和。 -/
theorem liftPackPowSum_eq_sum (a b c w0 w x : ℕ) (off : ℤ) :
    liftPackPowSum a b c w0 w x off =
      ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
        ((get x (addr b c i.val j.val k.val) w0 : ℤ) - off) *
          (Nat.choose a i.val : ℤ) * (Nat.choose b j.val : ℤ) * (Nat.choose c k.val : ℤ) *
          ((2 : ℤ) ^ w) ^ (addr b c i.val j.val k.val) := by
  unfold liftPackPowSum
  rw [powSum_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [powSum_eq_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [powSum_eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hpow :
      ((2 : ℤ) ^ w) ^ k.val *
        ((2 : ℤ) ^ ((c + 1) * w)) ^ j.val *
        ((2 : ℤ) ^ ((b + 1) * (c + 1) * w)) ^ i.val =
      ((2 : ℤ) ^ w) ^ (addr b c i.val j.val k.val) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    unfold addr
    ring
  calc
    (((get x (addr b c i.val j.val k.val) w0 : ℤ) - off) * (Nat.choose c k.val : ℤ) *
          ((2 : ℤ) ^ w) ^ k.val) *
        (Nat.choose b j.val : ℤ) * ((2 : ℤ) ^ ((c + 1) * w)) ^ j.val *
        (Nat.choose a i.val : ℤ) * ((2 : ℤ) ^ ((b + 1) * (c + 1) * w)) ^ i.val
      = ((get x (addr b c i.val j.val k.val) w0 : ℤ) - off) *
          (Nat.choose a i.val : ℤ) * (Nat.choose b j.val : ℤ) * (Nat.choose c k.val : ℤ) *
          (((2 : ℤ) ^ w) ^ k.val *
            ((2 : ℤ) ^ ((c + 1) * w)) ^ j.val *
            ((2 : ℤ) ^ ((b + 1) * (c + 1) * w)) ^ i.val) := by ring
    _ = ((get x (addr b c i.val j.val k.val) w0 : ℤ) - off) *
          (Nat.choose a i.val : ℤ) * (Nat.choose b j.val : ℤ) * (Nat.choose c k.val : ℤ) *
          ((2 : ℤ) ^ w) ^ (addr b c i.val j.val k.val) := by rw [hpow]

/-- 有符号整数左移 `s` 位（等价于乘以 `2^s`，避免构造超大幂 `(2^w)^addr`）。 -/
def mulTwoPow (z : ℤ) (s : ℕ) : ℤ :=
  match z with
  | Int.ofNat n => Int.ofNat (n <<< s)
  | Int.negSucc n => Int.negSucc (((n + 1) <<< s) - 1)

theorem mulTwoPow_eq (z : ℤ) (s : ℕ) : mulTwoPow z s = z * (2 : ℤ) ^ s := by
  cases z with
  | ofNat n =>
    simp [mulTwoPow, Nat.shiftLeft_eq]
  | negSucc n =>
    have hpos : 1 ≤ (n + 1) * 2 ^ s :=
      Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos (by decide : 0 < 2))
    simp only [mulTwoPow, Nat.shiftLeft_eq, Int.negSucc_eq]
    have hsub : (((n + 1) * 2 ^ s - 1 : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) * (2 : ℤ) ^ s := by
      exact_mod_cast Nat.sub_add_cancel hpos
    rw [hsub]
    push_cast
    ring

/-- 组合数递推：`choose n k * (n - k) / (k + 1) = choose n (k + 1)`。 -/
private lemma choose_step (n k : ℕ) :
    Nat.choose n k * (n - k) / (k + 1) = Nat.choose n (k + 1) := by
  rw [← Nat.choose_succ_right_eq n k]
  exact Nat.mul_div_cancel _ (Nat.succ_pos k)

private lemma get_zero (x w0 : ℕ) : get x 0 w0 = x % 2 ^ w0 := by
  simp [get]

private lemma get_div_pow_mul (x q p w0 : ℕ) :
    get (x / 2 ^ (q * w0)) p w0 = get x (p + q) w0 := by
  simp only [get, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_mul, Nat.add_comm (q * w0)]

private lemma div_pow_mul_div (x q1 q2 w0 : ℕ) :
    (x / 2 ^ (q1 * w0)) / 2 ^ (q2 * w0) = x / 2 ^ ((q1 + q2) * w0) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_mul]

/-- 单行打包（`k` 层）：流式右移 `x`、增量更新组合数 `choose c k`、按 `w` 位移位累乘。
    返回 `(本行打包值, 右移 n * w0 位后的剩余 x)`。 -/
def packRowAux (c mask w0 w : ℕ) (off : ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, _, _, x => (0, x)
  | n + 1, k, ch, x =>
    let cur : ℤ := ((x &&& mask : ℕ) : ℤ) - off
    let x1 : ℕ := x >>> w0
    let ch1 : ℕ := ch * (c - k) / (k + 1)
    let (rest, x2) := packRowAux c mask w0 w off n (k + 1) ch1 x1
    (cur * (ch : ℤ) + mulTwoPow rest w, x2)

/-- 单平面打包（`j` 层）：按行组合，行间移位步长 `(c + 1) * w`。 -/
def packPlaneAux (b c mask w0 w : ℕ) (off : ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, _, _, x => (0, x)
  | n + 1, j, ch, x =>
    let (rowVal, x1) := packRowAux c mask w0 w off (c + 1) 0 1 x
    let ch1 : ℕ := ch * (b - j) / (j + 1)
    let (rest, x2) := packPlaneAux b c mask w0 w off n (j + 1) ch1 x1
    (rowVal * (ch : ℤ) + mulTwoPow rest ((c + 1) * w), x2)

/-- 三维打包（`i` 层）：按平面组合，平面间移位步长 `(b + 1) * (c + 1) * w`。 -/
def packCubeAux (a b c mask w0 w : ℕ) (off : ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, _, _, x => (0, x)
  | n + 1, i, ch, x =>
    let (planeVal, x1) := packPlaneAux b c mask w0 w off (b + 1) 0 1 x
    let ch1 : ℕ := ch * (a - i) / (i + 1)
    let (rest, x2) := packCubeAux a b c mask w0 w off n (i + 1) ch1 x1
    (planeVal * (ch : ℤ) + mulTwoPow rest ((b + 1) * (c + 1) * w), x2)

/-- 可计算变宽三维打包函数：通过行（k）、平面（j）、三维（i）三层嵌套移位组合，
    避免为每个格子单独计算 `(2^w)^addr`、全量偏移 `x / 2^(addr*w0)` 及递归组合数。 -/
def liftPack (a b c w0 w x : ℕ) (off : ℤ) : ℤ :=
  (packCubeAux a b c (2 ^ w0 - 1) w0 w off (a + 1) 0 1 x).1

/-- 行级规约：与 `powSum` 等价且准确返回右移 `n * w0` 后的 `x`。 -/
theorem packRowAux_spec (c w0 w : ℕ) (off : ℤ) :
    ∀ (n k x : ℕ),
      packRowAux c (2 ^ w0 - 1) w0 w off n k (Nat.choose c k) x =
        (powSum n (fun r => ((get x r w0 : ℤ) - off) * (Nat.choose c (k + r) : ℤ)) w,
         x / 2 ^ (n * w0)) := by
  intro n
  induction n with
  | zero =>
    intro k x
    simp [packRowAux, powSum]
  | succ n ih =>
    intro k x
    simp only [packRowAux]
    rw [choose_step c k, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      ih (k + 1) (x / 2 ^ w0)]
    refine Prod.ext ?_ ?_
    · rw [mulTwoPow_eq]
      change ((x % 2 ^ w0 : ℕ) : ℤ) - off |> fun cur =>
        cur * (Nat.choose c k : ℤ) +
          powSum n (fun r => ((get (x / 2 ^ w0) r w0 : ℤ) - off) * (Nat.choose c (k + 1 + r) : ℤ)) w *
            (2 : ℤ) ^ w =
        powSum (n + 1) (fun r => ((get x r w0 : ℤ) - off) * (Nat.choose c (k + r) : ℤ)) w
      rw [powSum]
      simp only [get_zero, Nat.add_zero]
      congr 3
      funext r
      have hget : get (x / 2 ^ w0) r w0 = get x (r + 1) w0 := by
        simpa [Nat.one_mul] using get_div_pow_mul x 1 r w0
      rw [hget, show k + 1 + r = k + (r + 1) by omega]
    · simpa [Nat.one_mul, Nat.add_comm 1 n] using div_pow_mul_div x 1 n w0

/-- 平面级规约：与双层 `powSum` 等价且准确返回右移 `n * (c + 1) * w0` 后的 `x`。 -/
theorem packPlaneAux_spec (b c w0 w : ℕ) (off : ℤ) :
    ∀ (n j x : ℕ),
      packPlaneAux b c (2 ^ w0 - 1) w0 w off n j (Nat.choose b j) x =
        (powSum n (fun r =>
          powSum (c + 1) (fun k =>
            ((get x (r * (c + 1) + k) w0 : ℤ) - off) * (Nat.choose c k : ℤ)) w *
            (Nat.choose b (j + r) : ℤ)) ((c + 1) * w),
         x / 2 ^ (n * (c + 1) * w0)) := by
  intro n
  induction n with
  | zero =>
    intro j x
    simp [packPlaneAux, powSum]
  | succ n ih =>
    intro j x
    simp only [packPlaneAux]
    have hrow : packRowAux c (2 ^ w0 - 1) w0 w off (c + 1) 0 1 x =
        (powSum (c + 1) (fun k => ((get x k w0 : ℤ) - off) * (Nat.choose c k : ℤ)) w,
         x / 2 ^ ((c + 1) * w0)) := by
      simpa using packRowAux_spec c w0 w off (c + 1) 0 x
    rw [hrow, choose_step b j, ih (j + 1) (x / 2 ^ ((c + 1) * w0))]
    refine Prod.ext ?_ ?_
    · rw [mulTwoPow_eq]
      dsimp only
      conv_rhs => rw [powSum]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      congr 3
      funext r
      have hidx : (fun k =>
            ((get (x / 2 ^ ((c + 1) * w0)) (r * (c + 1) + k) w0 : ℤ) - off) *
              (Nat.choose c k : ℤ)) =
          (fun k =>
            ((get x ((r + 1) * (c + 1) + k) w0 : ℤ) - off) * (Nat.choose c k : ℤ)) := by
        funext k
        rw [get_div_pow_mul]
        have hpos : r * (c + 1) + k + (c + 1) = (r + 1) * (c + 1) + k := by ring
        rw [hpos]
      rw [hidx, show j + 1 + r = j + (r + 1) by omega]
    · have hdiv := div_pow_mul_div x (c + 1) (n * (c + 1)) w0
      have hmul : (c + 1) + n * (c + 1) = (n + 1) * (c + 1) := by ring
      simpa [Nat.mul_assoc, hmul] using hdiv

/-- 三维级规约：与三层 `powSum` 等价且准确返回右移 `n * ((b + 1) * (c + 1)) * w0` 后的 `x`。 -/
theorem packCubeAux_spec (a b c w0 w : ℕ) (off : ℤ) :
    ∀ (n i x : ℕ),
      packCubeAux a b c (2 ^ w0 - 1) w0 w off n i (Nat.choose a i) x =
        (powSum n (fun r =>
          powSum (b + 1) (fun j =>
            powSum (c + 1) (fun k =>
              ((get x (addr b c r j k) w0 : ℤ) - off) * (Nat.choose c k : ℤ)) w *
              (Nat.choose b j : ℤ)) ((c + 1) * w) *
            (Nat.choose a (i + r) : ℤ)) ((b + 1) * (c + 1) * w),
         x / 2 ^ (n * ((b + 1) * (c + 1)) * w0)) := by
  intro n
  induction n with
  | zero =>
    intro i x
    simp [packCubeAux, powSum]
  | succ n ih =>
    intro i x
    simp only [packCubeAux]
    have hplane : packPlaneAux b c (2 ^ w0 - 1) w0 w off (b + 1) 0 1 x =
        (powSum (b + 1) (fun j =>
          powSum (c + 1) (fun k =>
            ((get x (j * (c + 1) + k) w0 : ℤ) - off) * (Nat.choose c k : ℤ)) w *
            (Nat.choose b j : ℤ)) ((c + 1) * w),
         x / 2 ^ ((b + 1) * (c + 1) * w0)) := by
      simpa using packPlaneAux_spec b c w0 w off (b + 1) 0 x
    rw [hplane, choose_step a i, ih (i + 1) (x / 2 ^ ((b + 1) * (c + 1) * w0))]
    refine Prod.ext ?_ ?_
    · rw [mulTwoPow_eq]
      dsimp only
      conv_rhs => rw [powSum]
      simp only [addr, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      congr 3
      funext r
      have hidx : (fun j =>
            powSum (c + 1) (fun k =>
              ((get (x / 2 ^ ((b + 1) * (c + 1) * w0))
                (r * ((b + 1) * (c + 1)) + j * (c + 1) + k) w0 : ℤ) - off) *
                (Nat.choose c k : ℤ)) w * (Nat.choose b j : ℤ)) =
          (fun j =>
            powSum (c + 1) (fun k =>
              ((get x ((r + 1) * ((b + 1) * (c + 1)) + j * (c + 1) + k) w0 : ℤ) - off) *
                (Nat.choose c k : ℤ)) w * (Nat.choose b j : ℤ)) := by
        funext j
        congr 1
        congr 1
        funext k
        rw [get_div_pow_mul]
        have hpos :
            r * ((b + 1) * (c + 1)) + j * (c + 1) + k + (b + 1) * (c + 1) =
              (r + 1) * ((b + 1) * (c + 1)) + j * (c + 1) + k := by ring
        rw [hpos]
      rw [hidx, show i + 1 + r = i + (r + 1) by omega]
    · have hdiv := div_pow_mul_div x ((b + 1) * (c + 1)) (n * ((b + 1) * (c + 1))) w0
      have hmul : (b + 1) * (c + 1) + n * ((b + 1) * (c + 1)) =
          (n + 1) * ((b + 1) * (c + 1)) := by ring
      simpa [Nat.mul_assoc, hmul] using hdiv

/-- 计算版 `liftPack` 与三层 `powSum` 版 `liftPackPowSum` 恒等。 -/
theorem liftPack_eq_liftPackPowSum (a b c w0 w x : ℕ) (off : ℤ) :
    liftPack a b c w0 w x off = liftPackPowSum a b c w0 w x off := by
  have h := congr_arg Prod.fst (packCubeAux_spec a b c w0 w off (a + 1) 0 x)
  simpa [liftPack, liftPackPowSum] using h

/-- 主定理：`liftPack` 等于三维二项加权打包求和。 -/
theorem liftPack_eq_sum (a b c w0 w x : ℕ) (off : ℤ) :
    liftPack a b c w0 w x off =
      ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ k : Fin (c + 1),
        ((get x (addr b c i.val j.val k.val) w0 : ℤ) - off) *
          (Nat.choose a i.val : ℤ) * (Nat.choose b j.val : ℤ) * (Nat.choose c k.val : ℤ) *
          ((2 : ℤ) ^ w) ^ (addr b c i.val j.val k.val) := by
  rw [liftPack_eq_liftPackPowSum, liftPackPowSum_eq_sum]

-- 小样本内核核验（仅用标准内核归约，无 native_decide）
example : liftPack 0 0 0 4 8 0xA 3 = 7 := by decide
example : liftPack 0 0 0 4 8 0x1 3 = -2 := by decide
example : liftPack 1 1 1 3 8 0o76543210 3 = liftPackPowSum 1 1 1 3 8 0o76543210 3 := by decide
example : liftPack 2 1 2 2 6 0x123456789 2 = liftPackPowSum 2 1 2 2 6 0x123456789 2 := by decide

#print axioms powSum_eq_sum
#print axioms liftPackPowSum_eq_sum
#print axioms mulTwoPow_eq
#print axioms liftPack_eq_liftPackPowSum
#print axioms liftPack_eq_sum

end DT.Lean24B
