# LEXAVEL – Lexical Velocity

**LEXAVEL (Lexical Velocity)** is a customizable, high-speed wordlist generator designed to generate large-scale wordlists with flexible text construction and advanced customization capabilities.

The name combines two concepts:
- **Lexical** – Words, vocabulary, and lexicon.
- **Velocity** – Speed and rapid generation.

Together, *Lexical Velocity* represents LEXAVEL's core purpose: generating large volumes of customized words quickly and efficiently.

LEXAVEL uses a **Prefix / Main / Suffix** text-construction model, allowing users to combine different text components to create customized wordlists. It also provides multiple layers of positional and character-level constraints, giving users greater control over the generated output.

### Key Capabilities

- **Prefix / Main / Suffix Model:** Construct words by combining configurable text components.
- **Fix Position:** Define specific characters at particular positions.
- **Fix Characters:** Include required characters in generated words.
- **Within-Box Unique:** Apply character uniqueness constraints within individual input boxes.
- **Cross-Box Unique:** Apply uniqueness constraints across multiple input boxes.
- **Case Formatting:** Configure the case format of generated output.
- **Large-Scale Generation:** Generate extensive customized wordlists with a focus on speed and efficiency.

LEXAVEL aims to provide flexibility, precision, and performance in wordlist generation through a customizable approach to text construction.


## Linux requirements

- Python 3.10 or newer
- Tkinter for that Python version
- Git, if installing by cloning the repository
- Internet access for the first installation of the Excel export dependency

On Kali Linux, Ubuntu, or Parrot OS, if Python, Tkinter, or `venv` is missing,
install the operating-system packages first:

```sh
sudo apt update
sudo apt install git python3 python3-venv python3-tk
```

Do not use `sudo pip install`. LEXAVEL installs Python packages only inside its
own `.lexavel-venv` directory, avoiding Debian/Kali externally managed Python
packages (PEP 668).

## Install from GitHub

Clone the repository and run the installer from its project directory:

```sh
git clone <LEXAVEL repository URL>
cd <repository directory>
bash install.sh
```

The installer checks for a compatible Python interpreter and Tkinter, creates
the local virtual environment, installs or verifies only the dependencies in
`requirements.txt`, checks that they import correctly, and registers `LEXAVEL`
and `lexavel` in `~/.local/bin`. The current Excel export feature uses
`openpyxl`; the rest of the application uses Python's standard library and
Tkinter.

The installer adds `~/.local/bin` to the common Bash and Zsh startup files when
needed. Open a new terminal after installation. If your shell still cannot
find the commands, run:

```sh
export PATH="$HOME/.local/bin:$PATH"
```

To make that change permanent for another shell, add the same line to that
shell's startup file. The application and its launchers locate the checkout
used during installation, so you can launch from any working directory:

```sh
LEXAVEL
lexavel
```

## Update or repair

From the same checkout, pull updates and rerun the installer:

```sh
git pull
bash install.sh
```

The installer reuses its marked virtual environment. Compatible installed
packages are kept; missing or out-of-range dependencies are installed or
updated to satisfy `requirements.txt`. It will not replace unrelated commands
already present in `~/.local/bin`.

Check the source revision, Python version, dependency consistency, and launcher
registration with:

```sh
bash install.sh --status
```

## Uninstall

From the installed checkout, run:

```sh
bash uninstall.sh
```

This removes only launchers that point to this checkout, this installer's
marked `.lexavel-venv`, and the PATH entries it added. It leaves the project
source, settings, wordlists, and exported files in place. Remove the checkout
yourself only if you no longer need those files.

## Troubleshooting

- **No compatible Python:** install Python 3.10 or newer using your Linux
  distribution's package manager, then rerun `bash install.sh`.
- **Tkinter missing:** install `python3-tk` (or the matching package for your
  Python version). Tkinter is an operating-system Python component, not a pip
  package.
- **Cannot create `.lexavel-venv`:** install `python3-venv` and rerun the
  installer. The installer does not modify system packages.
- **Package download failed:** check the network or proxy, then rerun the
  installer. Pip's detailed error is printed; the system Python remains
  untouched.
- **Command not found:** start a new terminal or add `~/.local/bin` to the
  active shell's PATH as shown above.
- **Excel export says `openpyxl` is missing:** run `bash install.sh` from the
  installed checkout to repair and verify its dependencies.

## Windows

LEXAVEL supports Windows 10 and Windows 11.

### Download and Run

1. Visit the [LEXAVEL Releases](https://github.com/manish-dalwani/LEXAVEL/releases/tag/v1.0) page.
2. Download the latest `LEXAVEL.exe` file.
3. Open the downloaded executable to launch the application.

**No separate Python installation is required** when using the packaged executable.

## User Manual

New to LEXAVEL? Read the user manual to understand its features and learn how to generate customized wordlists.

- [User Manual (PDF)](/LEXAVEL_User_Manual.pdf)

## **Authors**
- [@manish-dalwani](https://github.com/manish-dalwani)

## **Contribute & Collaborate!**

If you find bugs, discover vulnerabilities, or want to add features, feel free to open an issue or submit a pull request. Let’s make this tool even better together! Connect with me on [**LinkedIn**](https://www.linkedin.com/in/manish-dalwani/)

## **License**
This project is licensed under [MPL-2.0](https://github.com/manish-dalwani/LEXAVEL/blob/main/LICENSE), meaning you can freely use and modify the code, but selling it without permission is not allowed.

