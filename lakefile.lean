-- SPDX-License-Identifier: Apache-2.0
-- vspa-tools: an assembler and a timing checker for the NXP VSPA2 vector DSP (LA9310, 16 AU).
import Lake
open Lake DSL

package «vspa-tools» where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib VspaModel

/-- `vspa-as`: the VSPA2 assembler, from the target description in `VspaModel/Target/`. -/
@[default_target]
lean_exe «vspa-as» where
  root := `VspaModel.Encode.Main

/-- `vspa-check`: static timing/hazard checker for hand-written `.sx` kernels. -/
@[default_target]
lean_exe «vspa-check» where
  root := `VspaModel.Timing.Main
