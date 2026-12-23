import Stage24
import Prove00Y24
import Prove01Y24
import Prove02Y24
import Prove03Y24
import Prove04Y24
import Prove05Y24
import Prove06Y24
import Prove07Y24
import Prove08Y24
import Prove09Y24
import Prove10Y24
import Prove11Y24
import Prove12Y24
import Prove13Y24
import Prove14Y24
import Prove15Y24
import Prove16Y24
import Prove17Y24
import Prove18Y24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24
open DT.Lanes24
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem sample00 : Certificate win00y win00v form00 :=
  ⟨by rfl,by rfl,bySide (by rfl) align00y r00y_ok,
    bySide (by rfl) align00v r00v_ok,byD (by rfl) align00d r00d_ok⟩
theorem reg00 : Regular (1/400) (1/200) :=
  full (A:=win00y.ang) (B:=win00v.ang) sample00 (by norm_num [win00y])
theorem sample01 : Certificate win01y win01v form01 :=
  ⟨by rfl,by rfl,bySide (by rfl) align01y r01y_ok,
    bySide (by rfl) align01v r01v_ok,byD (by rfl) align01d r01d_ok⟩
theorem reg01 : Regular (1/200) (1/100) :=
  full (A:=win01y.ang) (B:=win01v.ang) sample01 (by norm_num [win01y])
theorem sample02 : Certificate win02y win02v form02 :=
  ⟨by rfl,by rfl,bySide (by rfl) align02y r02y_ok,
    bySide (by rfl) align02v r02v_ok,byD (by rfl) align02d r02d_ok⟩
theorem reg02 : Regular (1/100) (3/200) :=
  full (A:=win02y.ang) (B:=win02v.ang) sample02 (by norm_num [win02y])
theorem sample03 : Certificate win03y win03v form03 :=
  ⟨by rfl,by rfl,bySide (by rfl) align03y r03y_ok,
    bySide (by rfl) align03v r03v_ok,byD (by rfl) align03d r03d_ok⟩
theorem reg03 : Regular (3/200) (1/50) :=
  full (A:=win03y.ang) (B:=win03v.ang) sample03 (by norm_num [win03y])
theorem sample04 : Certificate win04y win04v form04 :=
  ⟨by rfl,by rfl,bySide (by rfl) align04y r04y_ok,
    bySide (by rfl) align04v r04v_ok,byD (by rfl) align04d r04d_ok⟩
theorem reg04 : Regular (1/50) (3/100) :=
  full (A:=win04y.ang) (B:=win04v.ang) sample04 (by norm_num [win04y])
theorem sample05 : Certificate win05y win05v form05 :=
  ⟨by rfl,by rfl,bySide (by rfl) align05y r05y_ok,
    bySide (by rfl) align05v r05v_ok,byD (by rfl) align05d r05d_ok⟩
theorem reg05 : Regular (3/100) (1/25) :=
  full (A:=win05y.ang) (B:=win05v.ang) sample05 (by norm_num [win05y])
theorem sample06 : Certificate win06y win06v form06 :=
  ⟨by rfl,by rfl,bySide (by rfl) align06y r06y_ok,
    bySide (by rfl) align06v r06v_ok,byD (by rfl) align06d r06d_ok⟩
theorem reg06 : Regular (1/25) (1/20) :=
  full (A:=win06y.ang) (B:=win06v.ang) sample06 (by norm_num [win06y])
theorem sample07 : Certificate win07y win07v form07 :=
  ⟨by rfl,by rfl,bySide (by rfl) align07y r07y_ok,
    bySide (by rfl) align07v r07v_ok,byD (by rfl) align07d r07d_ok⟩
theorem reg07 : Regular (1/20) (63/1000) :=
  full (A:=win07y.ang) (B:=win07v.ang) sample07 (by norm_num [win07y])
theorem sample08 : Certificate win08y win08v form08 :=
  ⟨by rfl,by rfl,bySide (by rfl) align08y r08y_ok,
    bySide (by rfl) align08v r08v_ok,byD (by rfl) align08d r08d_ok⟩
theorem reg08 : Regular (63/1000) (9/100) :=
  full (A:=win08y.ang) (B:=win08v.ang) sample08 (by norm_num [win08y])
theorem sample09 : Certificate win09y win09v form09 :=
  ⟨by rfl,by rfl,bySide (by rfl) align09y r09y_ok,
    bySide (by rfl) align09v r09v_ok,byD (by rfl) align09d r09d_ok⟩
theorem reg09 : Regular (9/100) (4/25) :=
  full (A:=win09y.ang) (B:=win09v.ang) sample09 (by norm_num [win09y])
theorem sample10 : Certificate win10y win10v form10 :=
  ⟨by rfl,by rfl,bySide (by rfl) align10y r10y_ok,
    bySide (by rfl) align10v r10v_ok,byD (by rfl) align10d r10d_ok⟩
theorem reg10 : Regular (4/25) (6/25) :=
  full (A:=win10y.ang) (B:=win10v.ang) sample10 (by norm_num [win10y])
theorem sample11 : Certificate win11y win11v form11 :=
  ⟨by rfl,by rfl,bySide (by rfl) align11y r11y_ok,
    bySide (by rfl) align11v r11v_ok,byD (by rfl) align11d r11d_ok⟩
theorem reg11 : Regular (6/25) (8/25) :=
  full (A:=win11y.ang) (B:=win11v.ang) sample11 (by norm_num [win11y])
theorem sample12 : Certificate win12y win12v form12 :=
  ⟨by rfl,by rfl,bySide (by rfl) align12y r12y_ok,
    bySide (by rfl) align12v r12v_ok,byD (by rfl) align12d r12d_ok⟩
theorem reg12 : Regular (8/25) (39/100) :=
  full (A:=win12y.ang) (B:=win12v.ang) sample12 (by norm_num [win12y])
theorem sample13 : Certificate win13y win13v form13 :=
  ⟨by rfl,by rfl,bySide (by rfl) align13y r13y_ok,
    bySide (by rfl) align13v r13v_ok,byD (by rfl) align13d r13d_ok⟩
theorem reg13 : Regular (39/100) (11/25) :=
  full (A:=win13y.ang) (B:=win13v.ang) sample13 (by norm_num [win13y])
theorem sample14 : Certificate win14y win14v form14 :=
  ⟨by rfl,by rfl,bySide (by rfl) align14y r14y_ok,
    bySide (by rfl) align14v r14v_ok,byD (by rfl) align14d r14d_ok⟩
theorem reg14 : Regular (11/25) (13/25) :=
  full (A:=win14y.ang) (B:=win14v.ang) sample14 (by norm_num [win14y])
theorem sample15 : Certificate win15y win15v form15 :=
  ⟨by rfl,by rfl,bySide (by rfl) align15y r15y_ok,
    bySide (by rfl) align15v r15v_ok,byD (by rfl) align15d r15d_ok⟩
theorem reg15 : Regular (13/25) (13/20) :=
  full (A:=win15y.ang) (B:=win15v.ang) sample15 (by norm_num [win15y])
theorem sample16 : Certificate win16y win16v form16 :=
  ⟨by rfl,by rfl,bySide (by rfl) align16y r16y_ok,
    bySide (by rfl) align16v r16v_ok,byD (by rfl) align16d r16d_ok⟩
theorem reg16 : Regular (13/20) (22/25) :=
  full (A:=win16y.ang) (B:=win16v.ang) sample16 (by norm_num [win16y])
theorem sample17 : Certificate win17y win17v form17 :=
  ⟨by rfl,by rfl,bySide (by rfl) align17y r17y_ok,
    bySide (by rfl) align17v r17v_ok,byD (by rfl) align17d r17d_ok⟩
theorem reg17 : Regular (22/25) (21/20) :=
  full (A:=win17y.ang) (B:=win17v.ang) sample17 (by norm_num [win17y])
theorem sample18 : Certificate win18y win18v form18 :=
  ⟨by rfl,by rfl,bySide (by rfl) align18y r18y_ok,
    bySide (by rfl) align18v r18v_ok,byD (by rfl) align18d r18d_ok⟩
theorem reg18 : Regular (21/20) (1447/1000) :=
  full (A:=win18y.ang) (B:=win18v.ang) sample18 (by norm_num [win18y])
theorem middle : Regular (1/400) (1447/1000) := (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join (Regular.join reg00 reg01) reg02) reg03) reg04) reg05) reg06) reg07) reg08) reg09) reg10) reg11) reg12) reg13) reg14) reg15) reg16) reg17) reg18)
#print axioms middle
end DT.Fast24
